import Objects.Architecture.Ops
import NN.GraphSpec.Models.Mlp
import NN.Spec.Models.Mlp
import NN.Spec.Models.Cnn
import NN.Spec.Models.Autoencoder
import NN.Spec.Layers.Linear
import NN.Proofs.Analysis.Lipschitz.Network

/-! # Feed-forward models and TorchLean Euclidean utilities

This module folds the 5 reusable TorchLean helpers from `Models/Torch.lean`
(`affine_coordinate`, `layerBound`, `affine_lipschitz`, `vector`, `matrix`, plus the two-layer
`Torch.MLP` wrapper) together with the feed-forward architecture grammar zoo (`mlp`, `residualMlp`,
`autoencoder`, `cnn`) and their exact TorchLean `*_spec_eq` soundness theorems. -/

open Spec TorchLean TorchLean.Tensor NN.GraphSpec

namespace OpenTheory.Objects.Architecture

/-! ## Reusable TorchLean Euclidean linear-layer and tensor helpers -/

namespace Torch

noncomputable section

theorem affine_coordinate {d m : ℕ} (layer : LinearSpec ℝ d m)
    (x : Tensor ℝ [d]) (i : Fin m) :
    getScalar (linearSpec layer x) i =
      (∑ j, get2 layer.weights i j * getScalar x j) + getScalar layer.bias i := by
  simp [linearSpec, Spec.getScalar_mat_vec_mul_spec, Spec.getScalar_add_spec]

def layerBound {d m : ℕ} (layer : LinearSpec ℝ d m) : NNReal :=
  ⟨Proofs.matrixFrobeniusNorm layer.weights, Real.sqrt_nonneg _⟩

theorem affine_lipschitz {d m : ℕ} (layer : LinearSpec ℝ d m) :
    LipschitzWith (layerBound layer) (linearSpec layer) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [linearSpec, addSpec_eq_add, dist_add_right]
  have h := Proofs.linear_op_norm_bound layer.weights x y
  rw [Proofs.tensorL2Dist_eq_dist, Proofs.tensorL2Dist_eq_dist] at h
  convert! h using 1

/-- Two-layer ReLU MLP bundling two TorchLean `LinearSpec` layers over `ℝ`. -/
structure MLP (d m o : ℕ) where
  first : LinearSpec ℝ d m
  second : LinearSpec ℝ m o

def MLP.forward {d m o : ℕ} (net : MLP d m o) (x : Tensor ℝ [d]) : Tensor ℝ [o] :=
  linearSpec net.second (Activation.reluSpec (linearSpec net.first x))

theorem MLP.lipschitz {d m o : ℕ} (net : MLP d m o) :
    LipschitzWith (layerBound net.second * layerBound net.first) net.forward := by
  convert! (show LipschitzWith (layerBound net.second * (1 * layerBound net.first))
    (fun x => linearSpec net.second (Activation.reluSpec (linearSpec net.first x))) from
    (affine_lipschitz net.second).comp
      (Proofs.reluSpec_lipschitzWith.comp (affine_lipschitz net.first))) using 1
  simp

def MLP.residual {d m : ℕ} (net : MLP d m d) (x : Tensor ℝ [d]) : Tensor ℝ [d] :=
  x + net.forward x

theorem MLP.residual_lipschitz {d m : ℕ} (net : MLP d m d) :
    LipschitzWith (1 + layerBound net.second * layerBound net.first) net.residual :=
  LipschitzWith.id.add net.lipschitz

def vector {d : ℕ} (x : Fin d → ℝ) : Tensor ℝ [d] :=
  TorchLean.Tensor.Internal.Rep.ofFn (fun i => x i.1)

def matrix {d m : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) : Tensor ℝ [m, d] :=
  TorchLean.Tensor.Internal.Rep.ofFn (fun i => W i.1 i.2.1)

@[simp]
theorem getScalar_vector {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    getScalar (vector x) i = x i := by
  simp [vector, Tensor.getScalar_eq_apply, Tensor.Internal.Rep.get_ofFn]

@[simp]
theorem get2_matrix {d m : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) (i : Fin m) (j : Fin d) :
    get2 (matrix W) i j = W i j := by
  simp [matrix, get2_eq_apply, Tensor.Internal.Rep.get_ofFn]

end

end Torch

/-! ## Feed-forward models as grammar terms -/

namespace Zoo

open Arch Ops

variable {α : Type} [Scalar α]

/-! ### MLP -/

/-- The two-layer MLP `Linear → ReLU → Linear` from GraphSpec's linear primitive. -/
def mlp (d m o : ℕ) : Arch (Models.mlpParams d m o) [[d]] [[o]] :=
  seq (linear d m) (seq (act .relu [m]) (linear m o))

/-- The MLP term computes TorchLean's reference MLP (`Examples.mlpForward`). -/
theorem mlp_spec_eq {d m o : ℕ} (l₁ : LinearSpec α d m) (l₂ : LinearSpec α m o)
    (x : Tensor α [d]) :
    (mlp d m o).apply (.cons l₁.weights (.cons l₁.bias (.cons l₂.weights (.cons l₂.bias .nil))))
      x = Examples.mlpForward l₁ l₂ x := by
  rw [Examples.mlpForward, Examples.mlp_spec_forward_eq]
  rfl

/-- The parameter pack of a `Torch.MLP`. -/
def torchMlpParams {d m o : ℕ} (net : Torch.MLP d m o) : TensorPack ℝ (Models.mlpParams d m o) :=
  .cons net.first.weights (.cons net.first.bias (.cons net.second.weights
    (.cons net.second.bias .nil)))

/-- Over `ℝ`, the MLP term computes `Torch.MLP.forward`. -/
theorem mlp_torch_eq {d m o : ℕ} (net : Torch.MLP d m o) (x : Tensor ℝ [d]) :
    (mlp d m o).apply (torchMlpParams net) x = net.forward x := rfl

/-- A residual MLP block `x ↦ x + W₂ ReLU(W₁ x + b₁) + b₂`. -/
def residualMlp (d m : ℕ) : Arch (Models.mlpParams d m d) [[d]] [[d]] :=
  residual (mlp d m d)

/-- The residual MLP term computes `x + Examples.mlpForward l₁ l₂ x`, for every scalar backend. -/
theorem residualMlp_spec_eq {d m : ℕ} (l₁ : LinearSpec α d m) (l₂ : LinearSpec α m d)
    (x : Tensor α [d]) :
    (residualMlp d m).apply
      (.cons l₁.weights (.cons l₁.bias (.cons l₂.weights (.cons l₂.bias .nil))))
      x = Tensor.addSpec x (Examples.mlpForward l₁ l₂ x) := by
  rw [residualMlp, eval_residual, mlp_spec_eq]

/-- Over `ℝ`, the residual MLP term computes `Torch.MLP.residual`. -/
theorem residualMlp_torch_eq {d m : ℕ} (net : Torch.MLP d m d) (x : Tensor ℝ [d]) :
    (residualMlp d m).apply (torchMlpParams net) x = net.residual x := by
  rw [residualMlp, eval_residual, mlp_torch_eq]
  rfl

/-! ### Autoencoder -/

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

/-! ### Convolutional network -/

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

end Zoo

end OpenTheory.Objects.Architecture
