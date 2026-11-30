+++
id = "trained-ridge-tail"
pillar = "T4"
status = "proved"
region = ["iid", "bounded-support", "squared", "linear", "gradient-descent"]
region_lean = "informal"
lean = ["OpenTheory.TrainedRidge.trained_ridge_tail"]
blueprint = "lem:trained_ridge"
references = []
+++
# T4: Excess risk of trained ridge

Gradient-descent ridge iterates on a bounded population; combines a training bound (T3) with a covering bound (T4).
