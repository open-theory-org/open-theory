# Deep-learning research programme

The [assumption map](assumptions.md) gives parameterized ingredients and combinations used by
the [theorem map](theorems.md). The [JSON export](map.json) contains the profiles, compatible
slots, targets, and reference dispositions. This extends the [atlas](../map.md) while keeping
existing card identities and their proof status.

## What coverage means

`scope.toml` declares the profiles and their mathematical capabilities. Each profile specifies
task, population, sampling, architecture, parametrization, initialization, training procedure,
objective, evaluation and regime. A profile lists typical ingredients and permits named
subfamilies. Its example witnesses a meaningful choice of those ingredients in prose.
`assumptions.toml` gives each ingredient a parameterized description and links applicable atlas
definitions. A referenced primitive can be a special case, and its original status travels
with the link.

`claims.toml` declares claim forms by subject, observable, area, and mode. The checker enumerates
every profile × form combination. Missing capabilities identify combinations outside the
declared scope. Every compatible combination has at least one exact target, including a
quantitative conclusion and its hypotheses. Multiple distinct statements can use the same
slot. Applicability is a decision about which questions to record. For example, a minimax lower
bound still needs a rich hard-instance family and explicit quantification over learners.

Coverage is relative to this version of the profiles, forms, and reference selections.
The recorded census includes the existing Telgarsky notes and COLT open-problem audits, with
their existing fit or misfit decisions. Each misfit category has a disposition in the new
map and identifies any applicable profiles or claim forms. The additional primary-source
checks have explicit locators. A source tagged `background` motivates a proposed statement. A source tagged
`proof`, `poses`, or `counterexample` supports the corresponding status. The corpus can be
extended by adding documented source selections and classifying their claims.

## Adding targets

- Use an `atlas` alias for exactly the statement on an existing card. The alias uses the original
  status, region alignment, and Lean links, even when the profile is wider.
- Write a statement for a new target. State the metric and the variables being quantified.
  For a stochastic result, specify which randomness and validation dependence are allowed.
  For a comparison, state the common task, metric, and budget. For a limit, specify the
  scaling parameters and order of limits.
- Use `target` for proof or formalization work and `conjecture` for a proposed mathematical
  claim whose truth requires investigation. `published`, `sourced-open`, and `refuted` require
  a primary-source record and locator. Repository proof status is inherited from atlas
  cards through the existing Lean and comparator workflow.

Run `python3 tests/regression/check_atlas.py --write` to regenerate the maps, then run the
same command without `--write` to check the outputs. This verifies registry consistency,
reference integrity, and coverage of the declared product. Existing proof and comparator checks
continue to govern mathematical proof credit.
