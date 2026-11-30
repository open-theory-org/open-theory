+++
id = "bridge-population-distance"
kind = "distance"
axis = "population"
hypotheses = ["a class of bounded measurable tests (TestClass)", "finite measures (built into NearPopulation)"]
status = "proved"
lean = ["OpenTheory.Assumptions.TestClass", "OpenTheory.Assumptions.TestClass.integrable", "OpenTheory.Assumptions.ipmDist", "OpenTheory.Assumptions.NearPopulation", "OpenTheory.Assumptions.ipmDist_triangle", "OpenTheory.Assumptions.ipmDist_le_of_bound", "OpenTheory.Assumptions.subset_nearPopulation"]
blueprint = "def:bridge-near-population"
references = []
+++
# Distance: integral probability metric of a bounded measurable test class

`ipmDist 𝒯 P Q = ⨆ t ∈ 𝒯, |∫ t dP - ∫ t dQ|` for bounded measurable tests and finite measures, so
every integral is genuine. With the indicators of measurable sets it reads `sup_A |P A - Q A|`
(total variation; not formalized further); with a finite class it is what a finite battery of
statistics can see. Neighbourhoods: `NearPopulation 𝒯 ε 𝔓`.
