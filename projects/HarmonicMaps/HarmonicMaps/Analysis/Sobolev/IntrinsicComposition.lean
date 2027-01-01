/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.WeakEnergy
import HarmonicMaps.Geometry.Riemannian.IsometricScalarExtension
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Composition
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Retraction
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WitnessCongruence

/-!
# Intrinsic directional bounds for actual Sobolev compositions

Weak tangency is derived from the actual target membership. Compact scalar
extensions then construct the same H1 composition with its actual weak
differential and the original intrinsic directional constant.
-/

section
noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff NNReal

namespace DeGiorgi

variable {d n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ (Fin n)
local notation "G" => EuclideanSpace ℝ (Fin m)

/-- A derivative bound along the actual retraction-fixed target directions
gives the same bound along every source direction for the constructed H1
composition. The original weak differential and the same map are retained. -/
theorem exists_comp_contDiff_directional_bound_of_retraction
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → F}
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    {K U : Set F} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (r : F → F) (hr : ContDiffOn ℝ ∞ r U) (hrfix : ∀ y ∈ K, r y = y)
    (huK : ∀ᵐ x ∂volume.restrict Ω, u x ∈ K)
    (T : F → G) (hT : ContDiff ℝ 1 T)
    {C : ℝ} (hC : ∀ y, ‖fderiv ℝ T y‖ ≤ C)
    {L : ℝ≥0}
    (hbound : ∀ y ∈ K, ∀ w : F, fderiv ℝ r y w = w →
      ‖fderiv ℝ T y w‖ ≤ (L : ℝ) * ‖w‖)
    {c : E} {a : ℝ} (hball : Metric.closedBall c a ⊆ Ω) :
    ∃ hv : ∀ b, MemW1pWitness 2 (fun x => T (u x) b) (Metric.ball c a),
      (∀ x v, weakDifferential hv x v = fderiv ℝ T (u x) (weakDifferential hu x v)) ∧
      ∀ᵐ x ∂volume.restrict (Metric.ball c a), ∀ v : E,
        ‖weakDifferential hv x v‖ ≤ (L : ℝ) * ‖weakDifferential hu x v‖ := by
  obtain ⟨hv, hgrad⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_memW1pWitnesses_comp_contDiff_on_ball
      hΩ hu T hT hC hball
  have hcolumn (x : E) (j : Fin d) : weakGradientColumn hv x j =
      fderiv ℝ T (u x) (weakGradientColumn hu x j) := by
    apply PiLp.ext
    intro b
    exact hgrad b x j
  have hchain (x v : E) : weakDifferential hv x v =
      fderiv ℝ T (u x) (weakDifferential hu x v) := by
    rw [weakDifferential_apply, weakDifferential_apply, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, hcolumn]
  have hfixed (j : Fin d) :
      (fun x => fderiv ℝ r (u x) (weakGradientColumn hu x j))
        =ᵐ[volume.restrict (Metric.ball c a)] (fun x => weakGradientColumn hu x j) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.weakGrad_fixed_by_fderiv_retraction_on_ball
      hK hU hKU r hr hrfix hΩ hu huK hball j
  have hKB : ∀ᵐ x ∂volume.restrict (Metric.ball c a), u x ∈ K :=
    ae_mono (Measure.restrict_mono_set volume
      (Metric.ball_subset_closedBall.trans hball)) huK
  refine ⟨hv, hchain, ?_⟩
  filter_upwards [ae_all_iff.mpr hfixed, hKB] with x hx hxK
  intro v
  rw [hchain]
  apply hbound (u x) hxK
  rw [weakDifferential_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, hx j]

end DeGiorgi
end

end

noncomputable section
open Function Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology NNReal

namespace DeGiorgi

open DifferentialGeometry DifferentialGeometry.Geometry

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [CompactSpace N]
  {d n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ (Fin n)
local notation "G" => EuclideanSpace ℝ (Fin 1)

/-- Actual scalar H1 composition into a compact isometrically embedded
target. Neither the ambient extension nor weak tangency is supplied. The
exact weak differential and the original intrinsic constant are retained. -/
theorem exists_compact_isometric_scalar_composition
    {g : SmoothRiemannianMetric I N} {e : N → F}
    (he : IsRiemannianIsometricImmersion g (euclideanMetric (E := F)) e)
    (hemb : _root_.Topology.IsEmbedding e) {f : N → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {L : ℝ≥0}
    (hdf : ∀ p (w : TangentSpace I p),
      |(show ℝ from mfderiv I 𝓘(ℝ) f p w)| ≤ (L : ℝ) * Real.sqrt (g.inner p w w))
    {Ω : Set X} (hΩ : IsOpen Ω) (v : X → N)
    (hu : ∀ a, MemW1pWitness 2 (fun x => e (v x) a) Ω)
    {c : X} {a : ℝ} (hball : Metric.closedBall c a ⊆ Ω) :
    ∃ (T : F → ℝ) (C : ℝ), ContDiff ℝ ∞ T ∧ HasCompactSupport T ∧
      0 ≤ C ∧ (∀ y, ‖fderiv ℝ T y‖ ≤ C) ∧ (∀ p, T (e p) = f p) ∧
      ∃ hv : MemW1pWitness 2 (fun x => f (v x)) (Metric.ball c a),
        (∀ x ξ, inner ℝ (hv.weakGrad x) ξ =
          fderiv ℝ T (e (v x)) (weakDifferential hu x ξ)) ∧
        ∀ᵐ x ∂volume.restrict (Metric.ball c a), ∀ ξ : X,
          |inner ℝ (hv.weakGrad x) ξ| ≤ (L : ℝ) * ‖weakDifferential hu x ξ‖ := by
  let : Nonempty N := ⟨v 0⟩
  obtain ⟨r, U, T, C, hU, heU, hr, hleft, hT, hTc, _hTeq,
      hC0, hC, hTf, hdir⟩ := he.exists_compact_scalar_extension hemb hf hdf
  let j : ℝ →L[ℝ] G := ContinuousLinearMap.toSpanSingleton ℝ
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hj0 (t : ℝ) : j t 0 = t := by
    change (t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = t
    simp
  have hjnorm (t : ℝ) : ‖j t‖ = ‖t‖ := by
    change ‖t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = ‖t‖
    rw [norm_smul]
    norm_num [EuclideanSpace.single, PiLp.norm_single]
  let S : F → G := j ∘ T
  have hS : ContDiff ℝ ∞ S := j.contDiff.comp hT
  have hSc : HasCompactSupport S := hTc.comp_left (map_zero j)
  obtain ⟨CS, hCS⟩ := (hS.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hSc.fderiv (𝕜 := ℝ))
  have hDS (y : F) : fderiv ℝ S y = j.comp (fderiv ℝ T y) :=
    (j.hasFDerivAt.comp y (hT.differentiable (by simp) y).hasFDerivAt).fderiv
  have hR : ContDiffOn ℝ ∞ (e ∘ r) U :=
    (he.contMDiff.comp_contMDiffOn hr).contDiffOn
  have hfix : ∀ y ∈ range e, (e ∘ r) y = y := by
    rintro _ ⟨p, rfl⟩
    exact congrArg e (hleft p)
  have hSB : ∀ y ∈ range e, ∀ w : F, fderiv ℝ (e ∘ r) y w = w →
      ‖fderiv ℝ S y w‖ ≤ (L : ℝ) * ‖w‖ := by
    rintro _ ⟨p, rfl⟩ w hw
    rw [hDS, ContinuousLinearMap.comp_apply, hjnorm, Real.norm_eq_abs]
    exact hdir p w hw
  obtain ⟨hvec, hchain, hbound⟩ :=
    exists_comp_contDiff_directional_bound_of_retraction (m := 1) hΩ hu
      (isCompact_range he.continuous) hU heU (e ∘ r) hR hfix
      (Eventually.of_forall fun x => mem_range_self (v x))
      S (hS.of_le (by simp)) hCS hSB hball
  have hvalue (x : X) : S (e (v x)) 0 = f (v x) :=
    (hj0 (T (e (v x)))).trans (hTf (v x))
  let hv : MemW1pWitness 2 (fun x => f (v x)) (Metric.ball c a) :=
    (hvec 0).congr (Eventually.of_forall hvalue)
  refine ⟨T, C, hT, hTc, hC0, hC, hTf, hv, ?_, ?_⟩
  · intro x ξ
    change inner ℝ ((hvec 0).weakGrad x) ξ = _
    have hc := congrArg (fun z : G => z 0) (hchain x ξ)
    rw [weakDifferential_apply_component, hDS, ContinuousLinearMap.comp_apply, hj0] at hc
    exact hc
  · filter_upwards [hbound] with x hx
    intro ξ
    calc
      |inner ℝ (hv.weakGrad x) ξ| = ‖(weakDifferential hvec x ξ) 0‖ := by
        rw [weakDifferential_apply_component, Real.norm_eq_abs]
        rfl
      _ ≤ ‖weakDifferential hvec x ξ‖ := PiLp.norm_apply_le _ _
      _ ≤ (L : ℝ) * ‖weakDifferential hu x ξ‖ := hx ξ

end DeGiorgi

end
