/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeLimitJets
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Literal bounded continuous spatial jets of the actual kernel limit -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow DifferentialGeometry
open scoped Topology NNReal Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- Every positive-age spatial slice of the same actual limit is smooth on
the entire coordinate vector space, without completeness of the native carrier. -/
theorem RegularNativeKernelBlowupLimit.spatial_smooth
    {φ : F.RegularChart} {p : φ.Carrier} {t : φ.times} {r : ℕ → ℝ≥0}
    (B : RegularNativeKernelBlowupLimit φ p t r) {σ : ℝ} (hσ : 0 < σ) :
    ContDiff ℝ ∞ (B.kernelLimit σ) := by
  have hf : ContDiff ℝ ∞ (fun x : φ.Coord => (σ,x)) := by fun_prop
  have hm : MapsTo (fun x : φ.Coord => (σ,x)) univ
      ((Ioi 0 : Set ℝ) ×ˢ (univ : Set φ.Coord)) := fun _ _ => ⟨hσ,mem_univ _⟩
  have hslice : ContDiffOn ℝ ∞ (B.kernelLimit σ) univ := by
    simpa only [Function.comp_def,Function.uncurry] using B.smooth.comp hf.contDiffOn hm
  exact contDiffOn_univ.mp hslice

/-- Ordinary time differentiability is local inside the positive-age domain. -/
theorem RegularNativeKernelBlowupLimit.time_smooth
    {φ : F.RegularChart} {p : φ.Carrier} {t : φ.times} {r : ℕ → ℝ≥0}
    (B : RegularNativeKernelBlowupLimit φ p t r) {σ : ℝ} (hσ : 0 < σ) (x : φ.Coord) :
    ContDiffAt ℝ ∞ (fun τ => B.kernelLimit τ x) σ := by
  have hpoint : (σ,x) ∈ (Ioi 0 : Set ℝ) ×ˢ (univ : Set φ.Coord) := ⟨hσ,mem_univ x⟩
  have hj : ContDiffAt ℝ ∞ (Function.uncurry B.kernelLimit) (σ,x) :=
    B.smooth.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hpoint)
  simpa only [Function.comp_def,Function.uncurry,id_eq] using
    hj.comp σ (contDiffAt_id.prodMk contDiffAt_const)

/-- The value, gradient and actual curried Hessian are bounded continuous
functions at every positive age. Their pointwise values and both spatial
Fréchet derivatives are retained exactly. No derivative bound is supplied. -/
theorem RegularNativeKernelBlowupLimit.exists_bounded_spatial_jets
    {φ : F.RegularChart} {p : φ.Carrier} {t : φ.times} {r : ℕ → ℝ≥0}
    (B : RegularNativeKernelBlowupLimit φ p t r) :
    ∃ u : ℝ → BoundedContinuousFunction φ.Coord ℝ,
    ∃ du : ℝ → BoundedContinuousFunction φ.Coord (φ.Coord →L[ℝ] ℝ),
    ∃ d2u : ℝ → BoundedContinuousFunction φ.Coord (φ.Coord →L[ℝ] φ.Coord →L[ℝ] ℝ),
      (∀ σ : ℝ, 0 < σ → ∀ x, u σ x = B.kernelLimit σ x) ∧
      (∀ σ : ℝ, 0 < σ → ∀ x, du σ x = fderiv ℝ (B.kernelLimit σ) x) ∧
      (∀ σ : ℝ, 0 < σ → ∀ x, d2u σ x = fderiv ℝ (fderiv ℝ (B.kernelLimit σ)) x) ∧
      (∀ σ : ℝ, 0 < σ → ∀ x, HasFDerivAt (u σ : φ.Coord → ℝ) (du σ x) x) ∧
      (∀ σ : ℝ, 0 < σ → ∀ x,
        HasFDerivAt (du σ : φ.Coord → φ.Coord →L[ℝ] ℝ) (d2u σ x) x) := by
  classical
  let Pos := {σ : ℝ // 0 < σ}
  choose C hC hbound using fun (σ : Pos) (m : ℕ) =>
    B.exists_ordinary_mixed_jet_bound (a := σ) (b := σ) σ.2 le_rfl 0 m
  have hjet (σ : Pos) (m : ℕ) (x : φ.Coord) :
      ‖iteratedFDeriv ℝ m (B.kernelLimit σ) x‖ ≤ C σ m := by
    simpa only [iteratedDeriv_zero] using hbound σ m σ ⟨le_rfl,le_rfl⟩ x
  have hg (σ : Pos) : ContDiff ℝ ∞ (B.kernelLimit σ) := B.spatial_smooth σ.2
  have hg1 (σ : Pos) : ContDiff ℝ ∞ (fderiv ℝ (B.kernelLimit σ)) :=
    (contDiff_infty_iff_fderiv.mp (hg σ)).2
  have hg2 (σ : Pos) : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (B.kernelLimit σ))) :=
    (contDiff_infty_iff_fderiv.mp (hg1 σ)).2
  let v (σ : Pos) : BoundedContinuousFunction φ.Coord ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (B.kernelLimit σ) (hg σ).continuous (C σ 0)
      (fun x => by simpa only [norm_iteratedFDeriv_zero] using hjet σ 0 x)
  let d (σ : Pos) : BoundedContinuousFunction φ.Coord (φ.Coord →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fderiv ℝ (B.kernelLimit σ))
      (hg1 σ).continuous (C σ 1)
      (fun x => by simpa only [norm_iteratedFDeriv_one] using hjet σ 1 x)
  have hhbound (σ : Pos) (x : φ.Coord) :
      ‖fderiv ℝ (fderiv ℝ (B.kernelLimit σ)) x‖ ≤ C σ 2 := by
    calc
      _ = ‖iteratedFDeriv ℝ 1 (fderiv ℝ (B.kernelLimit σ)) x‖ :=
        (norm_iteratedFDeriv_one (fderiv ℝ (B.kernelLimit σ))).symm
      _ = ‖iteratedFDeriv ℝ 2 (B.kernelLimit σ) x‖ := norm_iteratedFDeriv_fderiv
      _ ≤ _ := hjet σ 2 x
  let dd (σ : Pos) : BoundedContinuousFunction φ.Coord (φ.Coord →L[ℝ] φ.Coord →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fderiv ℝ (fderiv ℝ (B.kernelLimit σ)))
      (hg2 σ).continuous (C σ 2) (hhbound σ)
  let u : ℝ → BoundedContinuousFunction φ.Coord ℝ :=
    fun σ => if hσ : 0 < σ then v ⟨σ,hσ⟩ else 0
  let du : ℝ → BoundedContinuousFunction φ.Coord (φ.Coord →L[ℝ] ℝ) :=
    fun σ => if hσ : 0 < σ then d ⟨σ,hσ⟩ else 0
  let d2u : ℝ → BoundedContinuousFunction φ.Coord (φ.Coord →L[ℝ] φ.Coord →L[ℝ] ℝ) :=
    fun σ => if hσ : 0 < σ then dd ⟨σ,hσ⟩ else 0
  have hu (σ : ℝ) (hσ : 0 < σ) (x : φ.Coord) : u σ x = B.kernelLimit σ x := by
    simp only [u,dite_eq_left hσ,v,BoundedContinuousFunction.ofNormedAddCommGroup]
    rfl
  have hdu (σ : ℝ) (hσ : 0 < σ) (x : φ.Coord) :
      du σ x = fderiv ℝ (B.kernelLimit σ) x := by
    simp only [du,dite_eq_left hσ,d,BoundedContinuousFunction.ofNormedAddCommGroup]
    rfl
  have hd2u (σ : ℝ) (hσ : 0 < σ) (x : φ.Coord) :
      d2u σ x = fderiv ℝ (fderiv ℝ (B.kernelLimit σ)) x := by
    simp only [d2u,dite_eq_left hσ,dd,BoundedContinuousFunction.ofNormedAddCommGroup]
    rfl
  refine ⟨u,du,d2u,hu,hdu,hd2u,?_,?_⟩
  · intro σ hσ x
    have hfunc : (u σ : φ.Coord → ℝ) = B.kernelLimit σ := funext (hu σ hσ)
    rw [hfunc,hdu σ hσ x]
    exact ((contDiff_infty_iff_fderiv.mp (B.spatial_smooth hσ)).1 x).hasFDerivAt
  · intro σ hσ x
    have hfunc : (du σ : φ.Coord → φ.Coord →L[ℝ] ℝ) =
        fderiv ℝ (B.kernelLimit σ) := funext (hdu σ hσ)
    rw [hfunc,hd2u σ hσ x]
    exact ((contDiff_infty_iff_fderiv.mp
      (contDiff_infty_iff_fderiv.mp (B.spatial_smooth hσ)).2).1 x).hasFDerivAt

end RicciFlow.VolumeDichotomy.Closing
