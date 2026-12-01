+++
id = "bridge-attention-ablation"
kind = "transfer"
axis = "architecture"
primitives = ["uses-attention"]
constant = "R(ablated) ≤ 2 R(full) + 2 B², with B the sum over the ablated heads of ‖W_O,h‖ times the value bound B_V,h"
hypotheses = ["hard-masked multi-head attention; the ablation zeros a set of heads without rescaling the others", "every ablated head has an unmasked key and values bounded by B_V,h, almost surely under the population", "squared loss", "a downstream residual stack with Lipschitz branches carries the perturbation through the recurrence E(t+1) = (1 + c_t) E(t) + ε_t"]
status = "proved"
lean = ["OpenTheory.AttentionAblation.ablation_population_mse_le", "OpenTheory.AttentionAblation.single_head_ablation_population_mse_le", "OpenTheory.AttentionAblation.ablation_pointwise_sq_error_le", "OpenTheory.AttentionAblation.multilayer_residual_perturbation"]
blueprint = "lem:attention_ablation"
references = []
+++
# Transfer along the architecture: a risk bound survives ablating attention heads

A bridge move on the learner's side: the guarantee is carried from one model to an edited model
(heads removed), not from one task to a nearby task. Zeroing the heads outside `keep` changes the
output of the attention layer by at most the sum of `‖W_O,h‖ B_V,h` over the removed heads, the
change propagates through a residual stack with a stated recurrence, and the population squared
risk of the ablated model is at most twice that of the full model plus twice the square of that
budget.
