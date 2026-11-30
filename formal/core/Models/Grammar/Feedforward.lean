import Models.Grammar.Ops
import NN.GraphSpec.Models.Mlp
import NN.Spec.Models.Mlp
import NN.Spec.Models.Cnn
import NN.Spec.Models.Autoencoder
import Models.Torch

/-! # Feed-forward models as grammar terms

Each model is a term of `Grammar.Arch`, and each `*_spec_eq` theorem proves that the term
computes TorchLean's standalone specification of the model, for every scalar backend and every
parameter value. The parameter encodings `*Params` list the tensors of the TorchLean parameter
structure in the order of the term's ABI.

| Model | Term | TorchLean reference |
| --- | --- | --- |
| two-layer MLP | `mlp` | `Examples.mlpForward` |
| residual MLP block | `residualMlp` | `x + Examples.mlpForward x` |

Over `ℝ`, `mlp_torch_eq` and `residualMlp_torch_eq` also relate the MLP terms to this repository's
`OpenTheory.Torch.MLP` (defined in `Models/Torch.lean`, not in TorchLean).
| autoencoder | `autoencoder` | `Spec.autoencoderForwardSpec` |
| two-block CNN | `cnn` | `Models.TwoBlockCnn.Model.forward` | -/

open Spec TorchLean TorchLean.Tensor NN.GraphSpec

namespace OpenTheory.Grammar.Zoo

open Arch Ops

variable {α : Type} [Scalar α]

/-! ## MLP -/

/-- The two-layer MLP `Linear → ReLU → Linear` from GraphSpec's linear primitive (the atoms of
GraphSpec's `Models.mlp` chain). -/
def mlp (d m o : ℕ) : Arch (Models.mlpParams d m o) [[d]] [[o]] :=
  seq (linear d m) (seq (act .relu [m]) (linear m o))

/-- The MLP term computes TorchLean's reference MLP (`Examples.mlpForward`). -/
theorem mlp_spec_eq {d m o : ℕ} (l₁ : LinearSpec α d m) (l₂ : LinearSpec α m o)
    (x : Tensor α [d]) :
    (mlp d m o).apply (.cons l₁.weights (.cons l₁.bias (.cons l₂.weights (.cons l₂.bias .nil))))
      x = Examples.mlpForward l₁ l₂ x := by
  rw [Examples.mlpForward, Examples.mlp_spec_forward_eq]
  rfl

/-- The parameter pack of a TorchLean MLP in `OpenTheory.Torch`. -/
def torchMlpParams {d m o : ℕ} (net : Torch.MLP d m o) : TensorPack ℝ (Models.mlpParams d m o) :=
  .cons net.first.weights (.cons net.first.bias (.cons net.second.weights
    (.cons net.second.bias .nil)))

/-- Over `ℝ`, the MLP term computes this repository's `OpenTheory.Torch.MLP.forward`. -/
theorem mlp_torch_eq {d m o : ℕ} (net : Torch.MLP d m o) (x : Tensor ℝ [d]) :
    (mlp d m o).apply (torchMlpParams net) x = net.forward x := rfl

/-- A residual MLP block `x ↦ x + W₂ ReLU(W₁ x + b₁) + b₂`. -/
def residualMlp (d m : ℕ) : Arch (Models.mlpParams d m d) [[d]] [[d]] :=
  residual (mlp d m d)

/-- The residual MLP term computes `x + Examples.mlpForward l₁ l₂ x` (TorchLean's reference MLP
with a skip connection), for every scalar backend. -/
theorem residualMlp_spec_eq {d m : ℕ} (l₁ : LinearSpec α d m) (l₂ : LinearSpec α m d)
    (x : Tensor α [d]) :
    (residualMlp d m).apply
      (.cons l₁.weights (.cons l₁.bias (.cons l₂.weights (.cons l₂.bias .nil))))
      x = Tensor.addSpec x (Examples.mlpForward l₁ l₂ x) := by
  rw [residualMlp, eval_residual, mlp_spec_eq]

/-- Over `ℝ`, the residual MLP term computes this repository's `OpenTheory.Torch.MLP.residual`
(defined in `Models/Torch.lean`, not in TorchLean). -/
theorem residualMlp_torch_eq {d m : ℕ} (net : Torch.MLP d m d) (x : Tensor ℝ [d]) :
    (residualMlp d m).apply (torchMlpParams net) x = net.residual x := by
  rw [residualMlp, eval_residual, mlp_torch_eq]
  rfl

/-! ## Autoencoder -/

/-- The parameter ABI of the one-hidden-layer autoencoder. -/
abbrev autoencoderParams (d h : ℕ) : List Shape := [[h, d], [h], [d, h], [d]]

/-- Autoencoder `Linear → activation → Linear` (encoder, then decoder). -/
def autoencoder (d h : ℕ) (k : Activation.Kind) : Arch (autoencoderParams d h) [[d]] [[d]] :=
  seq (linear d h) (seq (act k [h]) (linear h d))

/-- The parameter pack of a TorchLean autoencoder. -/
def autoencoderPack {d h : ℕ} (m : AutoencoderSpec α d h) : TensorPack α (autoencoderParams d h) :=
  .cons m.encoderWeight (.cons m.encoderBias (.cons m.decoderWeight (.cons m.decoderBias .nil)))

/-- The autoencoder term computes TorchLean's `autoencoderForwardSpec`. -/
theorem autoencoder_spec_eq {d h : ℕ} (m : AutoencoderSpec α d h) (x : Tensor α [d]) :
    (autoencoder d h m.activation).apply (autoencoderPack m) x = autoencoderForwardSpec m x :=
  rfl

/-! ## Convolutional network -/

section Cnn

open _root_.Models.TwoBlockCnn

variable {d : ℕ} (config : Config d) (inC : ℕ) (spatial : Tensor Nat [d]) (hCfg : config.WF)

/-- The two-block CNN `(Conv → ReLU → MaxPool)² → Flatten → Linear`, from GraphSpec's spatial
primitives (convolution, max pooling, flatten) and linear primitive. -/
def cnn :=
  seq (atom (.conv inC config.conv1Channels config.kernel config.conv1Stride
      config.conv1Padding spatial))
  (seq (act .relu _)
  (seq (atom (.maxPool config.conv1Channels config.poolKernel config.poolStride1
      config.poolPadding1
      (convOutSpatial spatial config.kernel config.conv1Stride config.conv1Padding)
      hCfg.poolKernel_ne_zero hCfg.poolStride1_ne_zero))
  (seq (atom (.conv config.conv1Channels config.conv2Channels config.kernel
      config.conv2Stride config.conv2Padding
      (_root_.Models.Cnn.blockOutSpatial spatial config.kernel config.conv1Stride
        config.conv1Padding config.poolKernel config.poolStride1 config.poolPadding1)))
  (seq (act .relu _)
  (seq (atom (.maxPool config.conv2Channels config.poolKernel config.poolStride2
      config.poolPadding2
      (convOutSpatial
        (_root_.Models.Cnn.blockOutSpatial spatial config.kernel config.conv1Stride
          config.conv1Padding config.poolKernel config.poolStride1 config.poolPadding1)
        config.kernel config.conv2Stride config.conv2Padding)
      hCfg.poolKernel_ne_zero hCfg.poolStride2_ne_zero))
  (seq (atom (.flatten _))
  (linear
    (_root_.Models.Cnn.featureSize config.conv2Channels spatial config.kernel config.conv1Stride
      config.conv1Padding config.conv2Stride config.conv2Padding config.poolKernel
      config.poolStride1 config.poolPadding1 config.poolStride2 config.poolPadding2)
    config.outputSize)))))))

/-- The parameter pack of a TorchLean two-block CNN. -/
def cnnPack (m : Model config inC spatial α hCfg) :=
  (TensorPack.cons m.conv1.kernel (.cons m.conv1.bias (.cons m.conv2.kernel (.cons m.conv2.bias
    (.cons m.head.weights (.cons m.head.bias .nil))))) :
    TensorPack α _)

/-- The CNN term computes TorchLean's two-block CNN (`Models.TwoBlockCnn.Model.forward`). -/
theorem cnn_spec_eq (m : Model config inC spatial α hCfg)
    (x : Tensor α (Shape.ofList (inC :: Tensor.to spatial (List Nat)))) :
    (cnn config inC spatial hCfg).apply (cnnPack config inC spatial hCfg m) x = m.forward x :=
  rfl

end Cnn

end OpenTheory.Grammar.Zoo
