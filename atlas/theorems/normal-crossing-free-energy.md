+++
id = "normal-crossing-free-energy"
quantity = "T4"
modality = "upper"
status = "proved"
region = ["iid", "realizes", "bayes-posterior", "log-loss", "normal-crossing-loss"]
region_lean = "informal"
lean = ["OpenTheory.Singular.freeEnergy_le", "OpenTheory.Singular.partition_lower"]
blueprint = "thm:normal_crossing_free_energy"
references = []
+++
# T4 upper bound: the free energy of a normal-crossing model

If `kᵢ₀ > 0`, the partition function `Z(n) = ∫ e^(−nK) φ` is at least `e^(−1) n^(−(hᵢ₀+1)/(2kᵢ₀)) ∏ᵢ 1/(hᵢ + 1)`, so
the free energy satisfies `−log Z(n) ≤ ((hᵢ₀ + 1)/(2kᵢ₀)) log n + 1 + Σᵢ log(hᵢ + 1)`.
