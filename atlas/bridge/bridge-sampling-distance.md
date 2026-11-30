+++
id = "bridge-sampling-distance"
kind = "distance"
axis = "sampling"
primitives = ["shifted"]
hypotheses = ["training and deployment probability laws on the same measurable example space", "a finite class of measurable tests valued in [0,1]"]
status = "proved"
lean = ["OpenTheory.Assumptions.ipmDist", "OpenTheory.Assumptions.TestClass.ofUnitInterval", "OpenTheory.Bridge.Sampling.battery", "OpenTheory.Assumptions.NearPopulation", "OpenTheory.Bridge.Sampling.risk_gap_le"]
blueprint = "def:w16-sampling-distance"
references = []
+++
# Distance between training and deployment laws

The distance is the largest absolute difference in test expectations under the two laws,
with empty maximum zero. The battery is a measurable test class with uniform bound 1
(`Sampling.battery`), and all statements, including `risk_gap_le`, take probability laws, so every
expectation is a genuine integral. It defines IPM neighbourhoods of the deployment law and bounds
the absolute risk gap for every parameter whose pointwise loss belongs to the test class.
