/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.PuncturedTensor
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.ChartGeometry
import DifferentialGeometry.Topology.Manifold.OpenSubtypeDiffeomorph
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.MetricGermRicci

/-! # Euclidean representatives of the genuine punctured limit -/

noncomputable section
open Set Filter Bundle Manifold TopologicalSpace
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "UTwo" => Tensor0SField (I := I₄) (M := puncturedBlowdown) ∞ 2

private theorem punctured_nonempty : Nonempty puncturedBlowdown :=
  ⟨⟨(EuclideanSpace.basisFun (Fin 4) ℝ) 0,
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ne_zero 0⟩⟩

/-- Euclidean chart used to compare global Euclidean metric and tensor
extensions with the true metric and tensor on the punctured space. -/
def puncturedChart : PartialDiffeomorph I₄ I₄ Cart puncturedBlowdown ∞ :=
  (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph I₄
    puncturedBlowdown punctured_nonempty).symm

theorem puncturedChart_source : puncturedChart.source = (puncturedBlowdown : Set Cart) :=
  DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target I₄
    puncturedBlowdown punctured_nonempty

theorem puncturedChart_apply {y : Cart} (hy : y ≠ 0) : puncturedChart y = ⟨y, hy⟩ :=
  DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_apply I₄
    puncturedBlowdown punctured_nonempty hy

set_option backward.isDefEq.respectTransparency false in
theorem puncturedChart_deriv {y : Cart} (hy : y ≠ 0) (v : Cart) :
    mfderiv I₄ I₄ puncturedChart y v = v := by
  have hs : y ∈ puncturedChart.source := puncturedChart_source.symm ▸ hy
  have hD := puncturedChart.contMDiffOn.contMDiffAt (puncturedChart.open_source.mem_nhds hs)
  have h := mfderiv_comp (I := I₄) (I' := I₄) (I'' := I₄) y
    ((contMDiff_subtype_val (I := I₄) (U := puncturedBlowdown) (n := ∞)).mdifferentiable
      (by simp) _) (hD.mdifferentiableAt (by simp))
  have he : (Subtype.val : puncturedBlowdown → Cart) ∘ puncturedChart =ᶠ[𝓝 y] id := by
    filter_upwards [puncturedBlowdown.isOpen.mem_nhds (show y ∈ puncturedBlowdown from hy)]
      with z hz
    exact congrArg Subtype.val (puncturedChart_apply hz)
  rw [he.mfderiv_eq,mfderiv_id] at h
  have hv := congrArg (fun d : Cart →L[ℝ] Cart => d v) h
  rw [mfderiv_subtype_val] at hv
  exact hv.symm

variable {G : SmoothRiemannianMetric I₄ puncturedBlowdown} {U : UTwo} {K : Set Cart}
local notation "Germ" => PullbackGerm puncturedChart G U K

theorem nonempty_puncturedGerm (G : SmoothRiemannianMetric I₄ puncturedBlowdown) (U : UTwo)
    (hK : IsCompact K) (hs : K ⊆ (puncturedBlowdown : Set Cart)) :
    Nonempty (PullbackGerm puncturedChart G U K) :=
  nonempty_pullbackGerm _ _ _ hK (puncturedChart_source.symm ▸ hs)

private theorem puncturedGerm_ne (P : Germ) {y : Cart} (hy : y ∈ P.region) : y ≠ 0 :=
  show y ∈ (puncturedBlowdown : Set Cart) from
    (show y ∈ puncturedChart.source from P.inside hy) |> fun h => by
      rwa [puncturedChart_source] at h

set_option backward.isDefEq.respectTransparency false in
theorem PullbackGerm.punctured_metric (P : Germ) {y : Cart} (hy : y ∈ P.region) (v w : Cart) :
    P.metric.inner y v w = G.inner (puncturedChart y) v w := by
  rw [P.metric_eq y hy,puncturedChart_deriv (puncturedGerm_ne P hy),
    puncturedChart_deriv (puncturedGerm_ne P hy)]

set_option backward.isDefEq.respectTransparency false in
theorem PullbackGerm.punctured_tensor (P : Germ) {y : Cart} (hy : y ∈ P.region) (v : Fin 2 → Cart) :
    P.tensor y v = U (puncturedChart y) v := by
  rw [P.tensor_eq y hy]
  exact congrArg (U (puncturedChart y)) (funext (fun i => puncturedChart_deriv
    (puncturedGerm_ne P hy) (v i)))

set_option backward.isDefEq.respectTransparency false in
theorem PullbackGerm.punctured_iterCov (P : Germ) {y : Cart} (hy : y ∈ P.region)
    (k : ℕ) (v : Fin (2 + k) → Cart) :
    iterCov P.metric 2 P.tensor k y v = iterCov G 2 U k (puncturedChart y) v := by
  let z : P.region := ⟨y,hy⟩
  let B := restrictOpen0S 2 (V := P.region) P.tensor
  have hD (q : P.region) (w : Cart) : mfderiv I₄ I₄ P.regionMap q w = w :=
    (P.regionMap_deriv q w).trans (puncturedChart_deriv (puncturedGerm_ne P q.property) w)
  have hf (q : P.region) (vs : Fin 2 → TangentSpace I₄ q) :
      B q vs = U (P.regionMap q) (fun i => mfderiv I₄ I₄ P.regionMap q (vs i)) := by
    simp_rw [hD]
    exact P.punctured_tensor q.property vs
  have h := Tensor.iter_cov_localPullMetric G P.regionMap P.regionMap_localDiffeomorph
    B U hf k z v
  rw [← P.metric_restrictOpen, Tensor.iter_cov_restrict_open] at h
  simp only [hD] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem PullbackGerm.punctured_curvature (P : Germ) {y : Cart} (hy : y ∈ P.region)
    (a b c d : Cart) :
    metricRm04StandardAt P.metric y a b c d =
      metricRm04StandardAt G (puncturedChart y) a b c d := by
  let z : P.region := ⟨y,hy⟩
  have h := metricRm04StandardAt_localPullMetric G P.regionMap
    P.regionMap_localDiffeomorph z a b c d
  rw [← P.metric_restrictOpen, metricRm04StandardAt_restrictOpen] at h
  have hd (v : Cart) : mfderiv I₄ I₄ P.regionMap z v = v :=
    (P.regionMap_deriv z v).trans (puncturedChart_deriv (puncturedGerm_ne P hy) v)
  simp only [mfderiv_subtype_val_apply,hd] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem PullbackGerm.punctured_ricci (P : Germ) {y : Cart} (hy : y ∈ P.region) (u v : Cart) :
    ricciTensor P.metric y u v = ricciTensor G (puncturedChart y) u v := by
  have h := P.ricci_apply hy u v
  rw [puncturedChart_deriv (puncturedGerm_ne P hy),
    puncturedChart_deriv (puncturedGerm_ne P hy)] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem PullbackGerm.punctured_lichnerowicz (P : Germ) {y : Cart} (hy : y ∈ P.region)
    (u v : Cart) :
    lichnerowiczValue P.metric P.tensor y u v = lichnerowiczValue G U (puncturedChart y) u v := by
  obtain ⟨b,hb⟩ := Tensor0SBundle.exists_orthonormal_basis P.metric y
  have hb' (i j) : G.inner (puncturedChart y) (b i) (b j) = if i=j then 1 else 0 :=
    (P.punctured_metric hy _ _).symm.trans (hb i j)
  rw [lichnerowiczValue_eq_frame P.metric P.tensor y b hb,
    lichnerowiczValue_eq_frame G U (puncturedChart y) b hb',
    frameLichnerowicz_fixed_basis P.metric P.tensor b hb b _
      (metricInverseInBasis_of_orthonormal P.metric b hb),
    frameLichnerowicz_fixed_basis G U b hb' b _ (metricInverseInBasis_of_orthonormal G b hb')]
  simp only [P.punctured_iterCov hy, P.punctured_tensor hy, P.punctured_ricci hy,
    P.punctured_curvature hy]
  rfl

end BryantLaw
