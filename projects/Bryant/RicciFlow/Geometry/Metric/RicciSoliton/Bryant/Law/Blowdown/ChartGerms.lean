/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.HeightTranslation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.PolarChart
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.CrossTensorPullback
import DifferentialGeometry.Geometry.Metric.Construction.OpenExtension
import DifferentialGeometry.Geometry.Metric.Construction.TensorBumpExtension
import DifferentialGeometry.Geometry.Metric.Tensor.IsometryNorm

/-! # Smooth representatives on compact pieces of a partial chart

The finite-scale metrics and tensors are defined geometrically on the end
chart. On a neighborhood of each prescribed compact set they have global
smooth representatives on the coordinate space. Every covariant spatial
derivative norm there equals the corresponding intrinsic norm on the end.
-/

noncomputable section
open Set Filter Bundle Manifold TopologicalSpace
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "EuTwo" => Tensor0SField (I := I₄) (M := Euc 4) (n := ∞) 2
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
local notation "MTwo" => Tensor0SField (I := I₄) (M := M) (n := ∞) 2

/-- Smooth representatives of an actual metric and tensor pullback together
with one common neighborhood of the compact set where they agree. -/
structure PullbackGerm (Φ : PartialDiffeomorph I₄ I₄ (Euc 4) M ∞)
    (g : SmoothRiemannianMetric I₄ M) (B : MTwo) (K : Set (Euc 4)) where
  /-- Open neighborhood on which both representatives agree with their pullbacks. -/
  region : Opens (Euc 4)
  covers : K ⊆ region
  inside : (region : Set (Euc 4)) ⊆ Φ.source
  /-- Smooth Euclidean-space representative of the pulled-back metric. -/
  metric : SmoothRiemannianMetric I₄ (Euc 4)
  /-- Smooth Euclidean-space representative of the pulled-back two-tensor. -/
  tensor : EuTwo
  metric_eq : ∀ x ∈ region, ∀ u v : Euc 4, metric.inner x u v =
    g.inner (Φ x) (mfderiv I₄ I₄ Φ x u) (mfderiv I₄ I₄ Φ x v)
  tensor_eq : ∀ x ∈ region, ∀ v : Fin 2 → Euc 4,
    tensor x v = B (Φ x) (fun j => mfderiv I₄ I₄ Φ x (v j))

variable {Φ : PartialDiffeomorph I₄ I₄ (Euc 4) M ∞} {g : SmoothRiemannianMetric I₄ M}
    {B : MTwo} {K : Set (Euc 4)}

set_option backward.isDefEq.respectTransparency false in
theorem nonempty_pullbackGerm [T2Space M] (Φ : PartialDiffeomorph I₄ I₄ (Euc 4) M ∞)
    (g : SmoothRiemannianMetric I₄ M) (B : MTwo) (hK : IsCompact K) (hKs : K ⊆ Φ.source) :
    Nonempty (PullbackGerm Φ g B K) := by
  let S : Opens (Euc 4) := ⟨Φ.source, Φ.open_source⟩
  have hS : (S : Set (Euc 4)) ⊆ Φ.source := Subset.rfl
  let T : Opens M := ⟨Φ '' (S : Set (Euc 4)), image_opens_isOpen Φ hS⟩
  let ψ : S ≃ₘ⟮I₄,I₄⟯ T := DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ hS
  let G₀ := Diffeomorph.pullbackMetricCross (g.restrictOpen T) ψ
  let A₀ := pullbackTensor02FieldCross ψ (restrictOpen0S 2 (V := T) B)
  obtain ⟨L,hL,hKL,hLS⟩ := exists_compact_between hK Φ.open_source hKs
  obtain ⟨χ,hχ,_,hχL,hχs,_⟩ := Analysis.exists_mfd_bump (I := I₄) hL Φ.open_source hLS
  obtain ⟨A,hA,_⟩ := exists_tensor_bump_extension S 2 A₀ χ hχ hχs
  obtain ⟨G₁⟩ := Geometry.nonempty_smoothRiemannianMetric (I := I₄) (M := Euc 4)
  obtain ⟨G,O,hLO,hOS,hG,_⟩ := exists_smooth_metric_agrees_on_neighborhood_of_is_closed
    G₁ S G₀ hL.isClosed hLS
  let V : Opens (Euc 4) := O ⊓ ⟨interior L, isOpen_interior⟩
  have hVO {x : Euc 4} (hx : x ∈ V) : x ∈ O := hx.1
  have hVL {x : Euc 4} (hx : x ∈ V) : x ∈ L := interior_subset hx.2
  have hd (x : S) (v : Euc 4) : mfderiv I₄ I₄ ψ x v = mfderiv I₄ I₄ Φ (x : Euc 4) v :=
    DifferentialGeometry.PartialDiffeomorph.mfderiv_toOpensDiffeo Φ hS x v
  refine ⟨⟨V, fun x hx => ⟨hLO (interior_subset (hKL hx)), hKL hx⟩,
    fun x hx => hOS (hVO hx), G, A, ?_, ?_⟩⟩
  · intro x hx u v
    rw [hG x (hVO hx)]
    dsimp only [G₀]
    rw [Diffeomorph.pullbackMetricCross_inner, hd, hd]
    rfl
  · intro x hx v
    have hs := hOS (hVO hx)
    rw [hA x hs, show χ x = 1 from hχL.self_of_nhdsSet (hVL hx), one_mul]
    dsimp only [A₀]
    rw [pullbackTensor02FieldCross_apply]
    change B (Φ x) (fun i => mfderiv I₄ I₄ ψ (⟨x,hs⟩ : S) (v i)) = _
    simp_rw [hd]

set_option backward.isDefEq.respectTransparency false in
/-- Exact equality of all covariant derivative norms on the region where the
representative equals the pullback. Neither a jet bound nor any derivative
equality is assumed as part of `PullbackGerm`. -/
theorem PullbackGerm.normSq_iterCov [T2Space M] {B : MTwo} (P : PullbackGerm Φ g B K) (k : ℕ)
    {x : Euc 4} (hx : x ∈ P.region) :
    normSq0S P.metric x (2+k) (iterCov P.metric 2 P.tensor k x) =
      normSq0S g (Φ x) (2+k) (iterCov g 2 B k (Φ x)) := by
  let S := P.region
  let T : Opens M := ⟨Φ '' (S : Set (Euc 4)), image_opens_isOpen Φ P.inside⟩
  let ψ : S ≃ₘ⟮I₄,I₄⟯ T := DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ P.inside
  have hd (y : S) (v : Euc 4) : mfderiv I₄ I₄ ψ y v = mfderiv I₄ I₄ Φ (y : Euc 4) v :=
    DifferentialGeometry.PartialDiffeomorph.mfderiv_toOpensDiffeo Φ P.inside y v
  apply Tensor.normSq0S_iterCov_of_metric_isometry_on_opens P.metric g S T ψ _ P.tensor B _ k
    (⟨x,hx⟩ : S)
  · intro y v w
    rw [hd, hd]
    exact P.metric_eq y y.property _ _
  · intro y v
    simp_rw [hd]
    exact P.tensor_eq y y.property _

set_option backward.isDefEq.respectTransparency false in
/-- Normalized pullback in a moving end chart. This form relates the original
soliton derivative norm directly to the Euclidean representatives. -/
theorem PullbackGerm.normSq_scaled_iterCov [T2Space M] {B : MTwo} {r : ℝ} (hr : 0 < r) (m : ℝ)
    (P : PullbackGerm Φ (scaleMetric r⁻¹ (inv_pos.mpr hr) g) (m • B) K) (k : ℕ)
    {x : Euc 4} (hx : x ∈ P.region) :
    normSq0S P.metric x (2+k) (iterCov P.metric 2 P.tensor k x) =
      r^(2+k) * m^2 * normSq0S g (Φ x) (2+k) (iterCov g 2 B k (Φ x)) := by
  rw [P.normSq_iterCov k hx, Tensor.iterCov_scaleMetric, Tensor.iterCov_smul]
  rw [normSq0S_scale]
  change ((r⁻¹)⁻¹)^(2+k) * normSq0S g (Φ x) (2+k) (m • iterCov g 2 B k (Φ x)) = _
  rw [normSq0S_smul]
  simp only [inv_inv]
  ring

end BryantLaw
