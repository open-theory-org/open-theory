+++
id = "sparse-parity"
name = "Sparse parity"
kind = "elementary"
fixes = { task = ["deterministic", "junta", "add-hom", "factors-through"], population = ["uniform"], sampling = ["iid"] }
unknown = []
lean = ["OpenTheory.Assumptions.Instances.Parity.target", "OpenTheory.Assumptions.Instances.Parity.task", "OpenTheory.Assumptions.Instances.Parity.region"]
facts = ["OpenTheory.Assumptions.Instances.Parity.task_deterministic", "OpenTheory.Assumptions.Instances.Parity.target_junta", "OpenTheory.Assumptions.Instances.Parity.target_isAddHom", "OpenTheory.Assumptions.Instances.Parity.target_factorsThrough"]
evidence = []
references = [{ key = "barak2022hidden", relation = "background" }]
+++
# Instance: Sparse parity

`d` uniform bits, label the parity of the bits in `J`, IID: a linear functional over `𝔽₂` and a junta.
