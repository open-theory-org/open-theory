+++
id = "modular-addition"
name = "Modular addition"
kind = "elementary"
fixes = { task = ["deterministic", "group-law", "add-hom", "equivariant", "invariant"], population = ["uniform"], sampling = ["without-replacement"] }
unknown = []
lean = ["OpenTheory.Assumptions.Instances.ModularAddition.target", "OpenTheory.Assumptions.Instances.ModularAddition.task", "OpenTheory.Assumptions.Instances.ModularAddition.region"]
facts = ["OpenTheory.Assumptions.Instances.ModularAddition.task_deterministic", "OpenTheory.Assumptions.Instances.ModularAddition.target_groupLaw", "OpenTheory.Assumptions.Instances.ModularAddition.target_isAddHom", "OpenTheory.Assumptions.Instances.ModularAddition.target_equivariant", "OpenTheory.Assumptions.Instances.ModularAddition.target_invariant", "OpenTheory.Assumptions.Instances.ModularAddition.population_probability"]
evidence = []
references = [{ key = "power2022grokking", relation = "background" }]
+++
# Instance: Modular addition

Pairs in `ZMod p`, uniform, label `a + b`, `n` distinct training pairs: the family behind grokking. The target is a morphism of abelian groups.
