/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashTimeModulus

/-! # The literal time derivative as a bounded continuous field -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow DifferentialGeometry
open scoped Topology NNReal Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The ordinary time derivative is smooth in the spatial variable at each
positive age; this is obtained from the actual joint derivative. -/
theorem RegularNativeKernelBlowupLimit.time_derivative_spatial_smooth
    {φ : F.RegularChart} {p : φ.Carrier} {t : φ.times} {r : ℕ → ℝ≥0}
    (B : RegularNativeKernelBlowupLimit φ p t r) {σ : ℝ} (hσ : 0 < σ) :
    ContDiff ℝ ∞ (fun x : φ.Coord => deriv (fun τ => B.kernelLimit τ x) σ) := by
  let S : Set (ℝ × φ.Coord) := Ioi 0 ×ˢ univ
  have hopen : IsOpen S := isOpen_Ioi.prod isOpen_univ
  have hf : ContDiffOn ℝ ∞ (fderiv ℝ (Function.uncurry B.kernelLimit)) S :=
    B.smooth.fderiv_of_isOpen hopen (by simp)
  have hjet : ContDiffOn ℝ ∞
      (fun q => fderiv ℝ (Function.uncurry B.kernelLimit) q (1,0)) S :=
    hf.clm_apply contDiffOn_const
  have hs : ContDiff ℝ ∞ (fun x : φ.Coord => (σ,x)) := by fun_prop
  have hm : MapsTo (fun x : φ.Coord => (σ,x)) univ S :=
    fun _ _ => ⟨hσ,mem_univ _⟩
  have hslice : ContDiff ℝ ∞
      (fun x : φ.Coord => fderiv ℝ (Function.uncurry B.kernelLimit) (σ,x) (1,0)) :=
    contDiffOn_univ.mp (hjet.comp hs.contDiffOn hm)
  have heq (x : φ.Coord) : deriv (fun τ => B.kernelLimit τ x) σ =
      fderiv ℝ (Function.uncurry B.kernelLimit) (σ,x) (1,0) := by
    have hpoint : (σ,x) ∈ S := ⟨hσ,mem_univ x⟩
    have hd := (B.smooth.contDiffAt (hopen.mem_nhds hpoint)).differentiableAt
      (by simp)
    have hc := hd.hasFDerivAt.comp_hasDerivAt σ
      ((hasDerivAt_id σ).prodMk (hasDerivAt_const σ x))
    exact hc.deriv
  simpa only [heq] using hslice

/-- For any bounded-continuous realization of the actual kernel slices, the
actual pointwise time derivative lifts to a derivative in the sup norm. -/
theorem RegularNativeKernelBlowupLimit.exists_bounded_time_derivative
    {φ : F.RegularChart} {p : φ.Carrier} {t : φ.times} {r : ℕ → ℝ≥0}
    (B : RegularNativeKernelBlowupLimit φ p t r)
    (u : ℝ → BoundedContinuousFunction φ.Coord ℝ)
    (hu : ∀ σ : ℝ, 0 < σ → ∀ x, u σ x = B.kernelLimit σ x) :
    ∃ dt : ℝ → BoundedContinuousFunction φ.Coord ℝ,
      (∀ σ : ℝ, 0 < σ → ∀ x,
        dt σ x = deriv (fun τ => B.kernelLimit τ x) σ) ∧
      (∀ σ : ℝ, 0 < σ → HasDerivAt u (dt σ) σ) := by
  classical
  let Pos := {σ : ℝ // 0 < σ}
  choose C hC hbound using fun σ : Pos =>
    B.exists_ordinary_mixed_jet_bound (a := σ) (b := σ) σ.2 le_rfl 1 0
  let d (σ : Pos) : BoundedContinuousFunction φ.Coord ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => deriv (fun τ => B.kernelLimit τ x) σ)
      (B.time_derivative_spatial_smooth σ.2).continuous (C σ)
      (fun x => by
        simpa only [norm_iteratedFDeriv_zero,iteratedDeriv_one] using
          hbound σ σ ⟨le_rfl,le_rfl⟩ x)
  let dt : ℝ → BoundedContinuousFunction φ.Coord ℝ :=
    fun σ => if hσ : 0 < σ then d ⟨σ,hσ⟩ else 0
  have hdt (σ : ℝ) (hσ : 0 < σ) (x : φ.Coord) :
      dt σ x = deriv (fun τ => B.kernelLimit τ x) σ := by
    simp only [dt,dite_eq_left hσ,d,BoundedContinuousFunction.ofNormedAddCommGroup]
    rfl
  refine ⟨dt,hdt,?_⟩
  intro σ hσ
  obtain ⟨M,hM,hm⟩ := B.exists_uniform_time_derivative_modulus
    (a := σ / 2) (b := 3 * σ / 2) (by positivity) (by linarith)
  have hσband : σ ∈ Icc (σ / 2) (3 * σ / 2) := ⟨by linarith,by linarith⟩
  have hnear (τ : ℝ) (hτ : ‖τ - σ‖ < σ / 4) :
      τ ∈ Icc (σ / 2) (3 * σ / 2) := by
    rw [Real.norm_eq_abs,abs_lt] at hτ
    constructor <;> linarith
  apply bounded_heat_hasDerivAt_of_uniform_time_derivative_modulus
    u dt (δ := σ / 4) (C := M) (by positivity) hM
  · intro τ hτ x
    have hτpos : 0 < τ := lt_of_lt_of_le (by positivity : 0 < σ / 2) (hnear τ hτ).1
    rw [hdt τ hτpos x]
    have hd := ((B.time_smooth hτpos x).differentiableAt (by simp)).hasDerivAt
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hτpos] with z hz
    exact hu z hz x
  · intro τ hτ x
    have hτpos : 0 < τ := lt_of_lt_of_le (by positivity : 0 < σ / 2) (hnear τ hτ).1
    rw [hdt τ hτpos x,hdt σ hσ x]
    exact hm σ hσband τ (hnear τ hτ) x

end RicciFlow.VolumeDichotomy.Closing
