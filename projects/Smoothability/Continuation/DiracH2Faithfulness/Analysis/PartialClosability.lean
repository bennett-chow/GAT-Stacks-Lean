import Continuation.DiracH2Faithfulness.Analysis.WeakPartialClosedness
import Continuation.SpinCCompatibility.Donor.HermitianSectionChartL2
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Selected original scalar/vector closability declarations.
Exact fixed revisions and ranges are recorded in source-provenance.json.
No iterated Sobolev carrier or derivative selector is introduced here. -/

noncomputable section
namespace IndexTheory.Index.HermitianSectionH1
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal

section LinearTesting
variable {X F G : Type*} [MeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {μ : Measure X}

theorem clm_memLp (L : F →L[ℝ] G) {u : X → F} (hu : MemLp u 2 μ) :
    MemLp (fun x => L (u x)) 2 μ :=
  hu.of_le_mul (L.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (Eventually.of_forall (fun x => L.le_opNorm (u x)))

theorem clm_eLpNorm_tendsto_zero (L : F →L[ℝ] G) {u : ℕ → X → F}
    (hu : ∀ n, AEStronglyMeasurable (u n) μ)
    (h0 : Tendsto (fun n => eLpNorm (u n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => L (u n x)) 2 μ) atTop (𝓝 0) := by
  have hbound (n : ℕ) : eLpNorm (fun x => L (u n x)) 2 μ ≤
      ENNReal.ofReal ‖L‖ * eLpNorm (u n) 2 μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (L.continuous.comp_aestronglyMeasurable (hu n))
      (Eventually.of_forall (fun x => L.le_opNorm (u n x))) 2
  have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖L‖) h0
    (Or.inr (by simp))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ht) (fun _ => bot_le) hbound

end LinearTesting

/-- If smooth scalar functions tend to zero in L2 and one actual partial
derivative tends to a measurable L2 function, that limit vanishes a.e. -/
private theorem scalar_partial_derivative_closable_l2
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (i : Fin d) {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ n, ContDiff ℝ 1 (u n))
    (huL2 : ∀ n, MemLp (u n) 2 (volume.restrict Ω))
    (hduL2 : ∀ n, MemLp (fun x => fderiv ℝ (u n) x (EuclideanSpace.single i 1))
      2 (volume.restrict Ω))
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : MemLp v 2 (volume.restrict Ω))
    (hu0 : Tendsto (fun n => eLpNorm (u n) 2 (volume.restrict Ω)) atTop (𝓝 0))
    (hduv : Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (u n) x (EuclideanSpace.single i 1) - v x)
        2 (volume.restrict Ω)) atTop (𝓝 0)) :
    v =ᵐ[volume.restrict Ω] 0 := by
  have hweak :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.hasWeakPartialDeriv_of_tendsto_eLpNorm
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) i huL2 hduL2
    (MemLp.zero : MemLp (0 : EuclideanSpace ℝ (Fin d) → ℝ) 2 (volume.restrict Ω)) hv
    (fun n => DeGiorgi.HasWeakPartialDeriv.of_contDiff hΩ (hu n))
    (by simpa using hu0) hduv
  have hz : DeGiorgi.HasWeakPartialDeriv i (0 : EuclideanSpace ℝ (Fin d) → ℝ)
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) Ω := by
    intro φ _ _ _
    simp
  exact hweak.ae_eq hΩ hz (hv.locallyIntegrable (by norm_num))
    locallyIntegrable_zero


/-- Actual vector-valued first derivatives are closable in L2. A finite
real coordinate basis applies the proved scalar weak-derivative theorem.
This includes complex finite-dimensional fibers by restriction to real scalars. -/
theorem partial_derivative_closable_l2
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (i : Fin d) {u : ℕ → EuclideanSpace ℝ (Fin d) → F}
    (hu : ∀ n, ContDiff ℝ 1 (u n))
    (huL2 : ∀ n, MemLp (u n) 2 (volume.restrict Ω))
    (hduL2 : ∀ n, MemLp (fun x => fderiv ℝ (u n) x (EuclideanSpace.single i 1))
      2 (volume.restrict Ω))
    {v : EuclideanSpace ℝ (Fin d) → F} (hv : MemLp v 2 (volume.restrict Ω))
    (hu0 : Tendsto (fun n => eLpNorm (u n) 2 (volume.restrict Ω)) atTop (𝓝 0))
    (hduv : Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (u n) x (EuclideanSpace.single i 1) - v x)
        2 (volume.restrict Ω)) atTop (𝓝 0)) :
    v =ᵐ[volume.restrict Ω] 0 := by
  let b := Module.finBasis ℝ F
  let L (j : Fin (Module.finrank ℝ F)) : F →L[ℝ] ℝ := (b.coord j).toContinuousLinearMap
  have hd (j : Fin (Module.finrank ℝ F)) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (fun y => L j (u n y)) x (EuclideanSpace.single i 1) =
        L j (fderiv ℝ (u n) x (EuclideanSpace.single i 1)) := by
    have hh := ((L j).hasFDerivAt.comp x
      ((hu n).differentiable (by simp)).differentiableAt.hasFDerivAt).fderiv
    exact congrArg (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ => T (EuclideanSpace.single i 1)) hh
  have hcoord (j : Fin (Module.finrank ℝ F)) :
      (fun x => L j (v x)) =ᵐ[volume.restrict Ω] 0 := by
    apply scalar_partial_derivative_closable_l2 hΩ i
      (fun n => (L j).contDiff.comp (hu n)) (fun n => clm_memLp (L j) (huL2 n))
      (fun n => by simpa only [Function.comp_def, hd] using clm_memLp (L j) (hduL2 n))
      (clm_memLp (L j) hv)
      (clm_eLpNorm_tendsto_zero (L j) (fun n => (huL2 n).aestronglyMeasurable) hu0)
    simpa only [Function.comp_def, Pi.sub_apply, hd, map_sub] using
      clm_eLpNorm_tendsto_zero (L j)
        (fun n => ((hduL2 n).sub hv).aestronglyMeasurable) hduv
  have hall : ∀ᵐ x ∂volume.restrict Ω, ∀ j, L j (v x) = 0 :=
    ae_all_iff.mpr hcoord
  filter_upwards [hall] with x hx
  change v x = 0
  apply b.ext_elem
  intro j
  have hj := hx j
  change b.repr (v x) j = 0 at hj
  simpa only [map_zero, Finsupp.zero_apply] using hj

theorem partial_derivative_closable_toLp_volume
    {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (i : Fin d) :
    ∀ {u : ℕ → EuclideanSpace ℝ (Fin d) → F},
      (∀ n, ContDiff ℝ 1 (u n)) →
      (huL2 : ∀ n, MemLp (u n) 2 volume) →
      (hduL2 : ∀ n, MemLp (fun x => fderiv ℝ (u n) x (EuclideanSpace.single i 1)) 2 volume) →
      ∀ {v : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))},
        Tendsto (fun n => (huL2 n).toLp (u n)) atTop (𝓝 0) →
        Tendsto (fun n => (hduL2 n).toLp
          (fun x => fderiv ℝ (u n) x (EuclideanSpace.single i 1))) atTop (𝓝 v) → v = 0 := by
  intro u hu huL2 hduL2 v hu0 hduv
  have hu0' : Tendsto (fun n => eLpNorm (u n) 2 volume) atTop (𝓝 0) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u huL2
      (0 : EuclideanSpace ℝ (Fin d) → F) MemLp.zero).mp (by simpa using hu0)
    simpa only [sub_zero] using h
  have hdv : Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (u n) x (EuclideanSpace.single i 1) - v x)
      2 volume) atTop (𝓝 0) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hduL2 v (Lp.memLp v)).mp
    simpa only [Lp.toLp_coeFn] using hduv
  have hz : v =ᵐ[volume] 0 := by
    have h := partial_derivative_closable_l2 (Ω := Set.univ) isOpen_univ i hu
      (by simpa only [Measure.restrict_univ] using huL2)
      (by simpa only [Measure.restrict_univ] using hduL2)
      (v := v) (by simpa only [Measure.restrict_univ] using Lp.memLp v)
      (by simpa only [Measure.restrict_univ] using hu0')
      (by simpa only [Measure.restrict_univ] using hdv)
    simpa only [Measure.restrict_univ] using h
  exact Lp.ext (hz.trans (Lp.coeFn_zero F 2 volume).symm)


end IndexTheory.Index.HermitianSectionH1
