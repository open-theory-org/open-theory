+++
id = "catoni-pac-bayes"
quantity = "T4"
modality = "upper"
status = "proved"
region = ["iid", "bounded01", "finite-class"]
region_lean = "statement"
lean = ["OpenTheory.Regions.catoni_pacBayes", "OpenTheory.PACBayes.catoni_pacBayes"]
blueprint = "thm:catoni_pac_bayes"
references = [{ key = "catoni2007pac", relation = "formalizes" }]
+++
# T4: Catoni's PAC-Bayes bound

Finite hypothesis space, loss in [0, 1], positive prior. `Regions.catoni_pacBayes` states it on a
setting with `Sampling.IID`, `Objective.Bounded01` and `Architecture.FiniteClass`.
