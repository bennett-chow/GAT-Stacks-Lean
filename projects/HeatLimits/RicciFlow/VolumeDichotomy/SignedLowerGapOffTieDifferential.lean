/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedLowerGapOffTieCurve
import RicciFlow.VolumeDichotomy.SignedTopScalarTrace

/-! # Intrinsic Hessian and drift trace of the actual lower gap off a tie -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set Matrix DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped Manifold ContDiff Topology Matrix.Norms.Frobenius BigOperators
namespace RicciFlow.VolumeDichotomy
private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
private local instance : ChartedSpace Mat Mat := chartedSpaceSelf _

private theorem offTie_gap_analytic_at (A : Mat) (μ : Fin 3 → ℝ)
    (hdiag : A = Matrix.diagonal μ) (h12 : μ 1 < μ 2) (h20 : μ 2 < μ 0)
    (hdom : A ∈ simpleTopProjectionDomain) :
    ContDiffAt ℝ ω (regularizedLowerBlockGap 0) A := by
  apply regularizedLowerBlockGap_contDiffAt (interior_subset hdom).1
  rw [lowerBlockSquaredGap_at_ordered_diagonal A μ hdiag h12 h20]
  nlinarith [sq_pos_of_pos (sub_pos.mpr h12)]

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual lower gap is smooth on an open neighborhood of every
ordered simple-spectrum center in the genuine top patch. -/
theorem horizontal_lower_gap_offTie_smooth_neighborhood
    (g : SmoothRiemannianMetric I M)
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M)
    (μ : Fin 3 → ℝ)
    (hdiag : horizontalHodgeSectionalMatrix g Y x = Matrix.diagonal μ)
    (h12 : μ 1 < μ 2) (h20 : μ 2 < μ 0)
    (hdom : horizontalHodgeSectionalMatrix g Y x ∈ simpleTopProjectionDomain) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ContMDiffOn I 𝓘(ℝ) ∞
      (fun y => regularizedLowerBlockGap 0 (horizontalHodgeSectionalMatrix g Y y)) U := by
  let A := horizontalHodgeSectionalMatrix g Y
  let V := interior {B : Mat | ContDiffAt ℝ ω (regularizedLowerBlockGap 0) B}
  have hs := offTie_gap_analytic_at (A x) μ hdiag h12 h20 hdom
  have hx : A x ∈ V := mem_interior_iff_mem_nhds.mpr (hs.eventually (by simp))
  have hA : Continuous A := continuous_iff_continuousAt.mpr fun y =>
    (horizontalHodgeSectionalMatrix_contMDiffAt g Y y).continuousAt
  refine ⟨A ⁻¹' V, isOpen_interior.preimage hA, hx, ?_⟩
  intro y hy
  have hωmem := (interior_subset : V ⊆
    {B : Mat | ContDiffAt ℝ ω (regularizedLowerBlockGap 0) B}) (show A y ∈ V from hy)
  change ContDiffAt ℝ ω (regularizedLowerBlockGap 0) (A y) at hωmem
  have hr : ContDiffAt ℝ ∞ (regularizedLowerBlockGap 0) (A y) := hωmem.of_le (by simp)
  exact (hr.contMDiffAt.comp y (horizontalHodgeSectionalMatrix_contMDiffAt g Y y)).contMDiffWithinAt

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
private theorem offTie_scalar_curve_deriv
    {u : M → ℝ} {γ : ℝ → M} {t : ℝ}
    (hu : ContMDiffAt I 𝓘(ℝ) ∞ u (γ t)) (hγ : ContMDiffAt 𝓘(ℝ) I ∞ γ t) :
    deriv (u ∘ γ) t = mvfderiv I u (γ t) (mfderiv 𝓘(ℝ) I γ t 1) := by
  have h := mvfderiv_comp_apply t (hu.mdifferentiableAt (by simp))
    (hγ.mdifferentiableAt (by simp)) (1 : TangentSpace 𝓘(ℝ, ℝ) t)
  rw [← h]
  unfold mvfderiv
  rw [mfderiv_eq_fderiv]
  change deriv (u ∘ γ) t = fderiv ℝ (u ∘ γ) t 1
  exact (fderiv_apply_one_eq_deriv).symm

variable [I.Boundaryless]

/-- The exact Hessian formula for the invariant lower gap, obtained from
constructed eigenbranches along the geodesic with the prescribed velocity. -/
theorem horizontal_lower_gap_offTie_hessian
    (g : SmoothRiemannianMetric I M)
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M)
    (μ : Fin 3 → ℝ)
    (hdiag : horizontalHodgeSectionalMatrix g Y x = Matrix.diagonal μ)
    (h12 : μ 1 < μ 2) (h20 : μ 2 < μ 0)
    (hdom : horizontalHodgeSectionalMatrix g Y x ∈ simpleTopProjectionDomain)
    (V : TangentSpace I x) :
    let A := horizontalHodgeSectionalMatrix g Y
    let c := fun y => regularizedLowerBlockGap 0 (A y)
    abstractHessian g c x V V = abstractHessian g (fun y => A y 2 2) x V V -
      abstractHessian g (fun y => A y 1 1) x V V +
      2 * ((∑ j ∈ Finset.univ.erase (2 : Fin 3),
        (mvfderiv I (fun y => A y j 2) x V) ^ 2 / (μ 2 - μ j)) -
        ∑ j ∈ Finset.univ.erase (1 : Fin 3),
        (mvfderiv I (fun y => A y j 1) x V) ^ 2 / (μ 1 - μ j)) := by
  intro A c
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨γ, ε, hε, hx, hvel, hgeo, _⟩ :=
    exists_geodesic_segment_with_initial_velocity g x V (U := univ) univ_mem
  subst x
  have hg := hgeo 0 ⟨by linarith, hε.le⟩
  have hγ := contMDiffAt_of_isGeodesicAt hg
  have eq_hess (u : M → ℝ) (hu : ContMDiffAt I 𝓘(ℝ) ∞ u (γ 0)) :
      abstractHessian g u (γ 0) V V = iteratedDeriv 2 (u ∘ γ) 0 := by
    have hv : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1 =
        (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) := rfl
    have hh := abstractHessian_apply_velocity_of_hasGeodesicEquationAt g
      (hu.of_le (by simp)) (hγ.of_le (by simp))
      (BoundarylessManifold.isInteriorPoint (I := I)) (hg.hasGeodesicEquationAt g)
    simpa only [hv, hvel] using hh
  have hentry (i j : Fin 3) : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => A y i j) (γ 0) :=
    tensor0SField_eval_smooth_slots_contMDiffAt (metricRm04 g)
      ![Y (horizontalHodgePair i).1, Y (horizontalHodgePair i).2,
        Y (horizontalHodgePair j).2, Y (horizontalHodgePair j).1] (γ 0)
  obtain ⟨U,hU,hx,hc⟩ := horizontal_lower_gap_offTie_smooth_neighborhood g Y (γ 0) μ
    hdiag h12 h20 hdom
  have hc0 : ContMDiffAt I 𝓘(ℝ) ∞ c (γ 0) := hc.contMDiffAt (hU.mem_nhds hx)
  have hd (i j : Fin 3) :
      deriv (fun s => horizontalHodgeSectionalMatrix g Y (γ s) i j) 0 =
      mvfderiv I (fun y => A y i j) (γ 0) V := by
    simpa only [hvel, Function.comp_def, A] using offTie_scalar_curve_deriv (hentry i j) hγ
  have hsym (s : ℝ) : (A (γ s))ᵀ = A (γ s) := by
    ext i j
    exact (pointwiseHorizontalHodgeMatrix_isHermitian g (γ s) (fun a => Y a (γ s))).apply i j
  have hs := (lowerGap_offTie_curve_calculus
    (horizontalHodgeSectionalMatrix_curve_contDiffAt g Y γ hγ) hsym hdiag h12 h20).2.2
  change iteratedDeriv 2 (c ∘ γ) 0 =
    iteratedDeriv 2 ((fun y => A y 2 2) ∘ γ) 0 -
      iteratedDeriv 2 ((fun y => A y 1 1) ∘ γ) 0 + _ at hs
  rw [← eq_hess c hc0, ← eq_hess (fun y => A y 2 2) (hentry 2 2),
    ← eq_hess (fun y => A y 1 1) (hentry 1 1)] at hs
  simpa only [hd] using hs

/-- The actual gap's first directional derivative is the difference of the
lower diagonal directional derivatives at the principal center. -/
theorem horizontal_lower_gap_offTie_mvfderiv
    (g : SmoothRiemannianMetric I M)
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M)
    (μ : Fin 3 → ℝ)
    (hdiag : horizontalHodgeSectionalMatrix g Y x = Matrix.diagonal μ)
    (h12 : μ 1 < μ 2) (h20 : μ 2 < μ 0)
    (hdom : horizontalHodgeSectionalMatrix g Y x ∈ simpleTopProjectionDomain)
    (V : TangentSpace I x) :
    let A := horizontalHodgeSectionalMatrix g Y
    mvfderiv I (fun y => regularizedLowerBlockGap 0 (A y)) x V =
      mvfderiv I (fun y => A y 2 2) x V - mvfderiv I (fun y => A y 1 1) x V := by
  intro A
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨γ, ε, hε, hx, hvel, hgeo, _⟩ :=
    exists_geodesic_segment_with_initial_velocity g x V (U := univ) univ_mem
  subst x
  have hγ := contMDiffAt_of_isGeodesicAt (hgeo 0 ⟨by linarith, hε.le⟩)
  have hentry (i j : Fin 3) : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => A y i j) (γ 0) :=
    tensor0SField_eval_smooth_slots_contMDiffAt (metricRm04 g)
      ![Y (horizontalHodgePair i).1, Y (horizontalHodgePair i).2,
        Y (horizontalHodgePair j).2, Y (horizontalHodgePair j).1] (γ 0)
  obtain ⟨U,hU,hx,hc⟩ := horizontal_lower_gap_offTie_smooth_neighborhood g Y (γ 0) μ
    hdiag h12 h20 hdom
  have hc0 := hc.contMDiffAt (hU.mem_nhds hx)
  have hd (u : M → ℝ) (hu : ContMDiffAt I 𝓘(ℝ) ∞ u (γ 0)) :
      deriv (u ∘ γ) 0 = mvfderiv I u (γ 0) V := by
    simpa only [hvel] using offTie_scalar_curve_deriv hu hγ
  have hsym (s : ℝ) : (A (γ s))ᵀ = A (γ s) := by
    ext i j
    exact (pointwiseHorizontalHodgeMatrix_isHermitian g (γ s) (fun a => Y a (γ s))).apply i j
  have hs := (lowerGap_offTie_curve_calculus
    (horizontalHodgeSectionalMatrix_curve_contDiffAt g Y γ hγ) hsym hdiag h12 h20).2.1
  change deriv ((fun y => regularizedLowerBlockGap 0 (A y)) ∘ γ) 0 =
    deriv ((fun y => A y 2 2) ∘ γ) 0 - deriv ((fun y => A y 1 1) ∘ γ) 0 at hs
  rw [hd _ hc0, hd _ (hentry 2 2), hd _ (hentry 1 1)] at hs
  exact hs

/-- Intrinsic scalar drift trace on the actual simple lower-spectrum branch.
Only the actual matrix coefficients occur on the right. -/
theorem horizontal_lower_gap_offTie_scalar_drift_trace
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4)
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M)
    (μ : Fin 3 → ℝ)
    (hdiag : horizontalHodgeSectionalMatrix g Y x = Matrix.diagonal μ)
    (h12 : μ 1 < μ 2) (h20 : μ 2 < μ 0)
    (hdom : horizontalHodgeSectionalMatrix g Y x ∈ simpleTopProjectionDomain) :
    let A := horizontalHodgeSectionalMatrix g Y
    let c := fun y => regularizedLowerBlockGap 0 (A y)
    let Δf := fun (u : M → ℝ) => laplacian (LeviCivita g) g u x - mvfderiv I u x (gradFun g f x)
    let e := signedDifferentiationFrame g hdim x
    let R := fun k : Fin 3 => ∑ i, ∑ j ∈ Finset.univ.erase k,
      (mvfderiv I (fun y => A y j k) x (e i x)) ^ 2 / (μ k - μ j)
    Δf c = Δf (fun y => A y 2 2) - Δf (fun y => A y 1 1) + 2*(R 2-R 1) := by
  intro A c Δf e R
  obtain ⟨U,hU,hx,hc⟩ := horizontal_lower_gap_offTie_smooth_neighborhood g Y x μ
    hdiag h12 h20 hdom
  have hentry (i j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun y => A y i j) := fun y =>
    tensor0SField_eval_smooth_slots_contMDiffAt (metricRm04 g)
      ![Y (horizontalHodgePair i).1, Y (horizontalHodgePair i).2,
        Y (horizontalHodgePair j).2, Y (horizontalHodgePair j).1] y
  have hlc := laplacian_eq_signed_frame_trace_of_germ g hdim x hU hx hc
  have hl2 := laplacian_eq_signed_frame_trace_of_germ g hdim x isOpen_univ (mem_univ x)
    (hentry 2 2).contMDiffOn
  have hl1 := laplacian_eq_signed_frame_trace_of_germ g hdim x isOpen_univ (mem_univ x)
    (hentry 1 1).contMDiffOn
  have hdc := horizontal_lower_gap_offTie_mvfderiv g Y x μ hdiag h12 h20 hdom (gradFun g f x)
  have hhs (i : Fin 4) := horizontal_lower_gap_offTie_hessian g Y x μ hdiag h12 h20 hdom (e i x)
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hhs i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib] at hsum
  change _ - _ = (_ - _) - (_ - _) + 2*(R 2-R 1)
  rw [hlc, hl2, hl1, hdc, hsum]
  ring

end RicciFlow.VolumeDichotomy
