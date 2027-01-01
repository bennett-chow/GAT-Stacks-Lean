/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CompactSupportHeatComparison
import RicciFlow.VolumeDichotomy.ConjugateFundamentalBarrierDifference
import RicciFlow.VolumeDichotomy.ConjugateFundamentalBarrierLocalization

/-! # Direct comparison with bounded forward heat on the canonical shrinker -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

/-- A bounded forward caloric solution below a nonnegative supersolution at
the initial time stays below it. The supersolution needs neither growth bounds
nor joint differentiability. The proper caloric potential controls infinity. -/
theorem canonical_bounded_forward_le_supersolution
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {Q a b C : ℝ} (hQ : 0 < Q) (hb : b < Q) (hab : a < b) (hC : 0 ≤ C)
    (u v : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hus : ∀ t ∈ Ioo a b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u t))
    (hbound : ∀ t ∈ Icc a b, ∀ x, u t x ≤ C)
    (hpos : ∀ t ∈ Icc a b, ∀ x, 0 ≤ v t x)
    (hvs : ∀ t ∈ Ioo a b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (v t))
    (huP : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (localSignScaledMetric hn Q hQ t)) (localSignScaledMetric hn Q hQ t)
        (u t) x) t)
    (hvt : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun s => v s x) t)
    (hvP : ∀ t ∈ Ioo a b, ∀ x, 0 ≤ heatOperator (localSignScaledMetric hn Q hQ) v t x)
    (hinit : ∀ x, u a x ≤ v a x) :
    ∀ t ∈ Icc a b, ∀ x, u t x ≤ v t x := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let G := localSignScaledMetric hn Q hQ
  let B := conjugateFundamentalProperBarrier hn Q a
  have hB := conjugateFundamentalProperBarrier_joint_smooth hn hQ a
  have hsub : Icc a b ×ˢ (univ : Set M) ⊆ Iio Q ×ˢ univ :=
    prod_mono (fun _ ht => ht.2.trans_lt hb) subset_rfl
  have hBc : ContinuousOn (Function.uncurry B) (Icc a b ×ˢ univ) := hB.continuousOn.mono hsub
  have hη (η : ℝ) (hη : 0 < η) : ∀ t ∈ Icc a b, ∀ x, u t x - η * B t x ≤ v t x := by
    let z := fun t x => u t x - η * B t x
    have hzh (t : ℝ) (ht : t ∈ Ioo a b) (x : M) :
        HasDerivAt (fun s => z s x) (laplacian (LeviCivita (G t)) (G t) (z t) x) t :=
      conjugateFundamentalProperBarrier_sub_heat hn hdim hQ (ht.2.trans hb) u
        (hus t ht) (huP t ht) x
    have hzs (t : ℝ) (ht : t ∈ Ioo a b) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (z t) :=
      (hus t ht).sub (contMDiff_const.mul
        (contMDiff_const.add (scalarCanonicalPotential_smooth hn (t/Q))))
    obtain ⟨χ, D, hχ, hD, hunit, hone, hzero, hres⟩ := exists_potential_cutoff_profile
    let R := C / η + 1
    have hR : 0 < R := by dsimp [R]; positivity
    obtain ⟨K, hK, hsup⟩ := regularitySpatialCutoff_uniform_support hn hQ hb hR hzero
    apply heat_le_of_compact_positive_difference G hab z v
      (hu.sub (continuousOn_const.mul hBc)) hv
      (fun t ht x => (hzh t ht x).differentiableAt) hvt
      (fun t ht _ => (hzs t ht).contMDiffAt.of_le (by simp))
      (fun t ht _ => (hvs t ht).contMDiffAt)
    · intro t ht x
      have h := hvP t ht x
      simpa only [heatOperator, (hzh t ht x).deriv, sub_self] using h
    · intro x
      have hB0 := (conjugateFundamentalProperBarrier_lower hn (a := a) hQ le_rfl
        (hab.trans hb) x).1
      dsimp only [z]
      exact (sub_le_self _ (mul_nonneg hη.le (zero_le_one.trans hB0))).trans (hinit x)
    · refine ⟨K, hK, ?_⟩
      intro t ht x hx
      have hF : R < scalarCanonicalPotential hn (t/Q) x := by
        by_contra! hsmall
        apply hx (hsup t ht.2 ?_)
        change χ (scalarCanonicalPotential hn (t/Q) x / R) ≠ 0
        rw [hone _ ((div_le_one hR).mpr hsmall)]
        exact one_ne_zero
      have hFB := (conjugateFundamentalProperBarrier_lower hn hQ ht.1
        (ht.2.trans_lt hb) x).2
      have hless : C / η < B t x := (lt_add_one _).trans (hF.trans_le hFB)
      have hpay : C < η * B t x := by simpa only [mul_comm η] using (div_lt_iff₀ hη).mp hless
      exact (sub_nonpos.mpr ((hbound t ht x).trans hpay.le)).trans (hpos t ht x)
  intro t ht x
  by_contra! hbad
  have hBp : 0 < B t x := zero_lt_one.trans_le
    (conjugateFundamentalProperBarrier_lower hn hQ ht.1 (ht.2.trans_lt hb) x).1
  let η := ((u t x - v t x) / 2) / B t x
  have hηpos : 0 < η := div_pos (half_pos (sub_pos.mpr hbad)) hBp
  have hh := hη η hηpos t ht x
  dsimp only [η] at hh
  rw [div_mul_cancel₀ _ hBp.ne'] at hh
  linarith

end RicciFlow.VolumeDichotomy
