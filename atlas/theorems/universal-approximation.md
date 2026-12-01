+++
id = "universal-approximation"
quantity = "T2"
modality = "upper"
status = "published"
region = ["continuous", "two-layer", "gen-torch-activation-activation-sigmoid", "bounded-support"]
region_lean = "informal"
lean = []
references = [{ key = "cybenko1989approximation", relation = "proves" }, { key = "telgarsky2021dlt", relation = "background" }]
+++
# T2 upper bound: universal approximation by two-layer networks

Cybenko (1989): with a continuous sigmoidal activation `σ`, finite sums `Σ aⱼ σ(wⱼ · x + bⱼ)` are
dense in the continuous functions on the unit cube, for the uniform norm. So for every continuous
target on a compact domain and every `ε > 0`, some width makes the uniform error, and hence the
approximation error under any loss continuous in the prediction, at most `ε`. The theorem gives no
width: rates need more structure on the target (Barron's class, smoothness). Hornik, Stinchcombe
and White (1989) prove it for arbitrary squashing activations (Telgarsky's notes, Theorem 2.3).
