+++
id = "bridge-population-distance"
kind = "distance"
axis = "population"
hypotheses = ["a class of measurable tests with a uniform bound (TestClass)", "finite measures (required by the signature of ipmDist)"]
status = "proved"
lean = ["OpenTheory.Assumptions.TestClass", "OpenTheory.Assumptions.TestClass.integrable", "OpenTheory.Assumptions.ipmDist", "OpenTheory.Assumptions.NearPopulation", "OpenTheory.Assumptions.ipmDist_triangle", "OpenTheory.Assumptions.ipmDist_le_of_bound", "OpenTheory.Assumptions.ipmDist_le", "OpenTheory.Assumptions.ipmDist_ne_top", "OpenTheory.Assumptions.ipmDist_eq_zero_iff", "OpenTheory.Assumptions.abs_real_univ_sub_le_ipmDist", "OpenTheory.Assumptions.subset_nearPopulation"]
blueprint = "def:bridge-near-population"
references = []
+++
# Distance: integral probability metric of a uniformly bounded measurable test class

`ipmDist 𝒯 P Q = ⨆ t ∈ 𝒯, |∫ t dP - ∫ t dQ|`, defined only for finite measures `P` and `Q` and
for measurable tests with a uniform bound `C`. Every integral is therefore genuine, and the
distance is at most `C (P univ + Q univ)`. For probability measures and the indicators of the
measurable sets it reads `sup_A |P A - Q A|`, the total-variation distance (for finite measures of
unequal mass this differs from half the total variation norm `‖P - Q‖ / 2`; this reading is not formalized further). With a
finite class it is what a finite battery of statistics can see. Neighbourhoods:
`NearPopulation 𝒯 ε 𝔓`.
