# Certificates: a checker in Lean

PolySolver answers a query with Implied when it finds a proof, and writes the proof as a
*certificate*: a JSON file whose entries are steps of the rules in Part A of
`src/polysolver/LOGICAL-FORMULATION.md`. This directory holds a checker for those files,
written in Lean 4. It is one program with one proof: `check` reads a certificate and says
yes or no, and a theorem says what a yes means. The theorem is proved once, for every
certificate, so checking a certificate is only running `check`.

## What the checker proves

The main theorem, in `Certificates/Soundness.lean`, is

```lean
theorem check_sound (c : Cert) (h : check c = true) : c.Sound
```

`Cert.Sound`, in `Certificates/Semantics.lean`, says:

- p is a prime above 2;
- for each answer whose verdict is implied, its proof is an entry i of the certificate;
- i rests only on Input and Def leaves;
- every model in which the facts of those leaves hold is a model of i's fact.

A model gives each variable a value in F_p. A variable listed in "inverses" with
polynomial d has the value d⁻¹ instead, with 0⁻¹ = 0. Each fact holds in a model as in
A1's tables.

The leaves an entry rests on are found entry by entry. A leaf (Input, Def, Name, Assume)
rests on itself. Split, Cases and Define list in "discharges", for each of their last
premises, the leaves that premise assumed, and those leaves do not count. Any other entry
rests on the leaves of its premises.

The theorem uses only Lean's three standard axioms:

```
'Certificates.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No proof uses `sorry`, `native_decide` or `decide`.

## What it trusts

- **The Lean kernel**, which checks the proof of `check_sound`.
- **`Certificates/Semantics.lean`**, which says what a certificate means. Read it to see
  that it says what A1 says. It is the only file whose content the theorem takes on trust.
- **`Certificates/Parse.lean`**, which reads the JSON file into the structures of
  Semantics.lean. The theorem is about what the parser reads, so the parser must read
  the format as certificate.py's docstring writes it.
- **The Lean compiler and runtime, and `Lean.Json`**, which run `check` on a file. The
  theorem is about `check` as Lean defines it; the program is its compiled form.
- **`Main.lean`**, whose exit code is the same test as `check`.
- **The Input and Def facts.** The checker takes them as given: Input leaves are the
  caller's facts, and Def leaves are the query's definitions. Whether they match a
  circuit's constraints is outside the checker.

Everything else, the polynomial arithmetic and every rule's check among it, is proved
correct, so a mistake there can make the checker reject a good step, never accept a bad
one.

## What it checks so far

Three rules are checked: Zero, Match and Rewrite (A2). An entry of any other rule is
rejected with "rule not supported yet", and so is every answer that rests on it. A Hole
is rejected, and every answer that rests on it.

How each is checked:

- **Zero** concludes e = 0. Its polynomial, expanded, is 0.
- **Match** reads e′ = 0 and concludes e = 0, with data "c". e − c·e′, expanded, is 0.
- **Rewrite** reads an equation E = 0, then a fact φ, and concludes φ′, with data "x". Let
  t be x − E, so that E = 0 gives x the value of t. φ and φ′ are the same kind of fact,
  with the same constants and sets, and each polynomial of φ, with x replaced by t,
  equals the polynomial of φ′ in its place, with x replaced by t. The variables of a
  onehot fact, and the variable a Case defines, count as polynomials. φ may not hold an
  integer range, not even inside an AnyOf.

Before reading any entry, the checker checks that p is a prime above 2, that entry ids
increase, and that no inverse's polynomial mentions an inverse variable. Each premise
must be an earlier entry that was accepted.

N(e), the integer value of an integer range's polynomial, is read from its terms of
degree 0 and 1, each coefficient being the sum over every term with that monomial. So it
does not depend on how e is written, and it is A1's N(e) for an affine e.

## Building and running

The checker uses Lean `v4.29.1` and Mathlib `v4.29.1`.

```sh
cd certificates
lake exe cache get            # fetches Mathlib, built; once
lake build                    # the proofs and the program
lake exe check-cert FILE.json
```

`lake exe check-cert FILE.json` prints one line per answer: OK, REJECTED with the entry
that failed and why, or unknown when the answer has no proof to check. It exits with 0
when the checker accepts the certificate, 1 when an implied answer or the whole
certificate is rejected, and 2 when the file cannot be read.

`lake exe check-cert --steps FILE.json` checks each step alone instead, taking its
premises' facts as given, and prints one line per entry. It is a test of the rules'
checks, and proves nothing.

To see the theorem's axioms, put `import Certificates` and
`#print axioms Certificates.check_sound` in a file and run `lake env lean` on it.

## The files

- `Certificates/Semantics.lean`: polynomials, facts and certificates, and what they mean.
- `Certificates/Poly.lean`: the arithmetic the checks use (a normal form, sums, products,
  powers, x ≔ t), each with a proof that it keeps a polynomial's value.
- `Certificates/Facts.lean`: comparing two facts place by place, and why the comparison
  keeps a fact true.
- `Certificates/Rule.lean`: what a rule's check must provide, its check and its soundness.
- `Certificates/Data.lean`: reading an entry's data: integers, variables, polynomials,
  terms and lists of these, with errors that name the field.
- `Certificates/Lemmas.lean`: what the rules' proofs share: ⟦e⟧, terms read as constants
  or variables, a fact's variables and why it depends only on their values, lawful
  valuations, polynomials at constant values, N(e) of an affine e, onehot sums.
- `Certificates/Rules/`: the rules, one file per part of the calculus:
  - `Equality.lean`: Zero, Match and Rewrite (A2);
  - `Ranges.lean`: A3's rules and SumSplit;
  - `NonzeroAndContradiction.lean`: A5's and A6's rules;
  - `Integer.lean`: A7's rules;
  - `Cases.lean`: A4's and A8's rules.
- `Certificates/Check.lean`: the checker: the entries in order, then the answers.
- `Certificates/Soundness.lean`: the main theorem.
- `Certificates/Parse.lean`: the JSON file, read into a certificate.
- `Main.lean`: the program `check-cert`.

## Adding a rule

A rule is a `Rule` (Rule.lean): its name, a check of one entry, and a proof that an entry
the check accepts is sound. The check gets the entry, its premises' facts in order, and
the leaves each premise rests on. Most rules only need their premises' facts: such a rule
is a `LocalRule`, whose proof shows that the conclusion holds wherever the premises hold.
A new rule is added to the list of its file in `Certificates/Rules/` (`rangeRules` in
Ranges.lean, for example); Check.lean's `rules` joins those lists, and nothing else
changes.
