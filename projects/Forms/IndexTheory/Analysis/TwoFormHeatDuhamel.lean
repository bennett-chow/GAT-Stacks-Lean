import IndexTheory.Analysis.TwoFormHeatEquation
import IndexTheory.Analysis.HodgeLaplacianTwoFormSpectralAction
import DifferentialGeometry.Analysis.Parabolic.AbstractSemigroup.Spectral.Duhamel
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Variation of constants for the actual two-form Hodge heat equation

Strong trajectories with the actual operator-domain condition agree with the
Bochner Duhamel integral. Continuity is required only on the time interval;
no operator-domain condition or time derivative is imposed at its endpoints.
-/
noncomputable section
open Manifold DifferentialGeometry Module.End Set
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace IndexTheory.Analysis

private theorem zero_of_nonnegative_decay {q : ℝ → ℝ} {r t : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hq : ContinuousOn q (Icc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt q (-r * q s) s) (h0 : q 0 = 0) :
    q t = 0 := by
  have hd2 : ∀ s ∈ interior (Icc 0 t),
      HasDerivAt (fun s => q s ^ 2) (-2 * r * q s ^ 2) s := by
    intro s hs
    rw [interior_Icc] at hs
    convert (hd s hs).pow 2 using 1
    ring
  have hanti : AntitoneOn (fun s => q s ^ 2) (Icc 0 t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) (hq.pow 2)
      (fun s hs => (hd2 s hs).hasDerivWithinAt)
      (fun s _ => by nlinarith [mul_nonneg hr (sq_nonneg (q s))])
  have hle := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  change q t ^ 2 ≤ q 0 ^ 2 at hle
  rw [h0, zero_pow (by decide : 2 ≠ 0)] at hle
  nlinarith [sq_nonneg (q t)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private theorem duhamel_of_continuous_forcing
    {u F : ℝ → (tensorL2AlternatingProjection g 2).range} {t : ℝ} (ht : 0 ≤ t)
    (hu : ContinuousOn u (Icc 0 t)) (hF : Continuous F)
    (hdom : ∀ s ∈ Ioo 0 t, u s ∈ (hodgeLaplacianTwoFormL2 g).domain)
    (hd : ∀ s, ∀ hs : s ∈ Ioo 0 t,
      HasDerivAt u (-hodgeLaplacianTwoFormL2 g ⟨u s, hdom s hs⟩ + F s) s) :
    u t = duhamel (twoFormHeatSemigroup g o) (u 0) F t := by
  let b := twoFormCurvatureShiftedResolventEigenbasis g
  let rate := fun i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)) =>
    (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)
  have hr : ∀ i, 0 ≤ rate i := fun i =>
    twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg g o i.1.property
  let v := abstractSpectralDuhamel b hr (u 0) F
  have hv : ContinuousOn v (Ici 0) :=
    duhamel_continuousOn (abstractSpectralBoundedC0Semigroup b hr) (u 0) hF
  apply b.repr.injective
  ext i
  let coeff : (tensorL2AlternatingProjection g 2).range →L[ℝ] ℝ :=
    innerSL ℝ (b i)
  have hcu : ContinuousOn (fun s => coeff (u s)) (Icc 0 t) :=
    coeff.continuous.comp_continuousOn hu
  have hcv : ContinuousOn (fun s => coeff (v s)) (Icc 0 t) :=
    coeff.continuous.comp_continuousOn (hv.mono Icc_subset_Ici_self)
  have hdu (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun s => coeff (u s)) (-rate i * coeff (u s) + coeff (F s)) s := by
    have h := coeff.hasFDerivAt.comp_hasDerivAt s (hd s hs)
    have hdiag : coeff (hodgeLaplacianTwoFormL2 g ⟨u s, hdom s hs⟩) =
        rate i * coeff (u s) := by
      simpa only [coeff, b, rate, HilbertBasis.repr_apply_apply, innerSL_apply_apply] using
        hodgeLaplacianTwoFormL2_repr_apply g ⟨u s, hdom s hs⟩ i
    simpa only [map_add, map_neg, hdiag, neg_mul] using! h
  have hdv (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun s => coeff (v s)) (-rate i * coeff (v s) + coeff (F s)) s := by
    simpa only [coeff, v, HilbertBasis.repr_apply_apply, innerSL_apply_apply] using
      abstractSpectralDuhamel_hasDerivAt_repr_apply b hr (u 0) hF hs.1 i
  have hz : coeff (u t) - coeff (v t) = 0 := by
    apply zero_of_nonnegative_decay (hr i) ht (hcu.sub hcv)
    · intro s hs
      have h := (hdu s hs).sub (hdv s hs)
      have he : (-rate i * coeff (u s) + coeff (F s)) -
          (-rate i * coeff (v s) + coeff (F s)) =
            -rate i * (coeff (u s) - coeff (v s)) := by ring
      rw [he] at h
      simpa only [Pi.sub_apply] using! h
    · change coeff (u 0) - coeff (v 0) = 0
      simp only [v, abstractSpectralDuhamel, duhamel_zero, sub_self]
  change b.repr (u t) i = b.repr (v t) i
  simpa only [coeff, HilbertBasis.repr_apply_apply, innerSL_apply_apply] using sub_eq_zero.mp hz

/-- Every strong solution of the actual Hodge heat equation satisfies variation
of constants. Forcing and trajectory continuity are needed only on `[0,t]`;
the actual unbounded operator domain and equation are required on `(0,t)`. -/
theorem eq_twoFormHeatSemigroup_add_integral_of_hasDerivAt
    {u F : ℝ → (tensorL2AlternatingProjection g 2).range} {t : ℝ} (ht : 0 ≤ t)
    (hu : ContinuousOn u (Icc 0 t)) (hF : ContinuousOn F (Icc 0 t))
    (hdom : ∀ s ∈ Ioo 0 t, u s ∈ (hodgeLaplacianTwoFormL2 g).domain)
    (hd : ∀ s, ∀ hs : s ∈ Ioo 0 t,
      HasDerivAt u (-hodgeLaplacianTwoFormL2 g ⟨u s, hdom s hs⟩ + F s) s) :
    u t = twoFormHeatSemigroup g o t (u 0) +
      ∫ s in (0 : ℝ)..t, twoFormHeatSemigroup g o (t - s) (F s) := by
  let Fext := fun s : ℝ => F (max 0 (min t s))
  have hclip : ∀ s : ℝ, max 0 (min t s) ∈ Icc 0 t := by
    intro s
    exact ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩
  have hFe : Continuous Fext :=
    hF.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclip
  have heq (s : ℝ) (hs : s ∈ Icc 0 t) : Fext s = F s := by
    simp only [Fext, min_eq_right hs.2, max_eq_right hs.1]
  have h := duhamel_of_continuous_forcing g o ht hu hFe hdom (by
    intro s hs
    rw [heq s ⟨hs.1.le, hs.2.le⟩]
    exact hd s hs)
  rw [h, duhamel]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  change twoFormHeatSemigroup g o (t - s) (Fext s) =
    twoFormHeatSemigroup g o (t - s) (F s)
  rw [heq s hs]

include o in
/-- Two strong trajectories for the actual Hodge equation with the same forcing
and initial value agree on their common closed time interval. -/
theorem twoFormHeatEquation_unique
    {u v F : ℝ → (tensorL2AlternatingProjection g 2).range} {T : ℝ}
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hF : ContinuousOn F (Icc 0 T)) (h0 : u 0 = v 0)
    (hdu : ∀ s ∈ Ioo 0 T, u s ∈ (hodgeLaplacianTwoFormL2 g).domain)
    (hdv : ∀ s ∈ Ioo 0 T, v s ∈ (hodgeLaplacianTwoFormL2 g).domain)
    (heu : ∀ s, ∀ hs : s ∈ Ioo 0 T,
      HasDerivAt u (-hodgeLaplacianTwoFormL2 g ⟨u s, hdu s hs⟩ + F s) s)
    (hev : ∀ s, ∀ hs : s ∈ Ioo 0 T,
      HasDerivAt v (-hodgeLaplacianTwoFormL2 g ⟨v s, hdv s hs⟩ + F s) s) :
    EqOn u v (Icc 0 T) := by
  intro t ht
  have hcc : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hoo : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl ht.2
  have hu' := eq_twoFormHeatSemigroup_add_integral_of_hasDerivAt g o ht.1
    (hu.mono hcc) (hF.mono hcc) (fun s hs => hdu s (hoo hs))
    (fun s hs => heu s (hoo hs))
  have hv' := eq_twoFormHeatSemigroup_add_integral_of_hasDerivAt g o ht.1
    (hv.mono hcc) (hF.mono hcc) (fun s hs => hdv s (hoo hs))
    (fun s hs => hev s (hoo hs))
  rw [hu', hv', h0]

/-- The error of a smooth approximate heat trajectory is minus the Duhamel
integral of its actual Hodge residual. The initial value is the same smooth
form as the exact heat trajectory; no kernel-column initial limit is assumed. -/
theorem twoFormHeatSemigroup_sub_smoothTrajectory_eq_integral
    (α : DifferentialForm I M 2) (P : ℝ → DifferentialForm I M 2)
    {R : ℝ → (tensorL2AlternatingProjection g 2).range} {t : ℝ} (ht : 0 ≤ t)
    (hP : ContinuousOn (fun s => smoothFormToAlternatingL2 g 2 (P s)) (Icc 0 t))
    (hR : ContinuousOn R (Icc 0 t)) (h0 : P 0 = α)
    (hres : ∀ s ∈ Ioo 0 t,
      HasDerivAt (fun s => smoothFormToAlternatingL2 g 2 (P s))
        (R s - smoothFormToAlternatingL2 g 2 (metricHodgeLaplacianTwoForm g o (P s))) s) :
    twoFormHeatSemigroup g o t (smoothFormToAlternatingL2 g 2 α) -
        smoothFormToAlternatingL2 g 2 (P t) =
      -(∫ s in (0 : ℝ)..t, twoFormHeatSemigroup g o (t - s) (R s)) := by
  have h := eq_twoFormHeatSemigroup_add_integral_of_hasDerivAt g o ht hP hR
    (fun s _ => smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain g o (P s))
    (by
      intro s hs
      rw [hodgeLaplacianTwoFormL2_smoothFormToAlternatingL2, add_comm, ← sub_eq_add_neg]
      exact hres s hs)
  rw [h0] at h
  rw [h]
  abel

end IndexTheory.Analysis
