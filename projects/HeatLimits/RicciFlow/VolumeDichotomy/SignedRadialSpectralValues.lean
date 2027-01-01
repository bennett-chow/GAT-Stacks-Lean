/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedGapFirstOrderLocal
import RicciFlow.VolumeDichotomy.SignedBandRadialBounds

import RicciFlow.VolumeDichotomy.SignedRadialHodgeCoefficients
import RicciFlow.VolumeDichotomy.SignedIntrinsicCoreGerm
import RicciFlow.VolumeDichotomy.SignedInnerTopDomain

/-! # Radial first derivatives of the intrinsic top eigenvalue and lower trace -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set MeasureTheory ProbabilityTheory Matrix DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology Matrix.Norms.Frobenius BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)] in
/-- The physical directional derivatives of w and b at a principal point are the
top diagonal derivative and the sum of the two lower diagonal derivatives. Lower
multiplicity is allowed. -/
theorem intrinsic_signed_spectral_directional_derivatives
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) {x : M} {e : Fin 3 → TangentSpace 𝓘(ℝ, E) x}
    (G : PotentialSynchronousFrameAt g f x e) (hp : 0 < normGradSqFun g f x)
    (V : TangentSpace 𝓘(ℝ, E) x) :
    let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
    let A := horizontalHodgeSectionalMatrix g G.horizontal
    A x = Matrix.diagonal (μ x) → (∀ j : Fin 3, j ≠ 0 → μ x j < μ x 0) →
      A x ∈ simpleTopProjectionDomain →
      mvfderiv 𝓘(ℝ, E) (fun y => μ y 0) x V = mvfderiv 𝓘(ℝ, E) (fun y => A y 0 0) x V ∧
      mvfderiv 𝓘(ℝ, E) (fun y => μ y 1+μ y 2) x V =
        mvfderiv 𝓘(ℝ, E) (fun y => A y 1 1) x V + mvfderiv 𝓘(ℝ, E) (fun y => A y 2 2) x V := by
  intro μ A hd hg hdom
  let I := 𝓘(ℝ, E)
  let w := fun y => (A y*topLineProjection (A y)).trace
  let d (k : Fin 3) : C^∞⟮I, M; ℝ⟯ := ⟨fun y => A y k k, fun y =>
    tensor0SField_eval_smooth_slots_contMDiffAt (metricRm04 g)
      ![G.horizontal (horizontalHodgePair k).1,G.horizontal (horizontalHodgePair k).2,
        G.horizontal (horizontalHodgePair k).2,G.horizontal (horizontalHodgePair k).1] y⟩
  have hspec := synchronous_signed_spectral_germs g f hdim G hp (hg 2 (by decide))
  have hw : mvfderiv I w x V = mvfderiv I (d 0) x V :=
    horizontal_top_value_mvfderiv g G.horizontal x (μ x) 0 hd hg hdom V
  have ht : mvfderiv I (fun y => μ y 0) x V = mvfderiv I w x V :=
    DifferentialGeometry.PDE.RicciFlow.mvfderiv_eventuallyEq_congr V
      (hspec.mono fun _ h => h.1.symm)
  refine ⟨ht.trans hw,?_⟩
  let b := fun y => μ y 1+μ y 2
  let t := fun y => d 0 y+d 1 y+d 2 y
  have he : b =ᶠ[𝓝 x] fun y => t y-w y := by
    filter_upwards [hspec] with y hy
    convert hy.2.1.symm using 1
    simp only [Matrix.trace,Fin.sum_univ_three,Matrix.diag,t,d,w]
    rfl
  have hL := DifferentialGeometry.PDE.RicciFlow.mvfderiv_eventuallyEq_congr V he
  have hm (k : Fin 3) := (d k).contMDiff.mdifferentiableAt (x := x) (by simp)
  have ht₁ := DFunLike.congr_fun (_root_.mvfderiv_add (hm 0) (hm 1)) V
  have ht₂ := DFunLike.congr_fun (_root_.mvfderiv_add ((hm 0).add (hm 1)) (hm 2)) V
  have hs := DFunLike.congr_fun (_root_.mvfderiv_sub (((hm 0).add (hm 1)).add (hm 2))
    ((horizontal_top_value_contMDiffAt g G.horizontal hdom).mdifferentiableAt (by simp))) V
  change mvfderiv I (fun y => d 0 y + d 1 y) x V = _ at ht₁
  change mvfderiv I t x V = mvfderiv I (fun y => d 0 y + d 1 y) x V + _ at ht₂
  change mvfderiv I (fun y => t y-w y) x V = mvfderiv I t x V-mvfderiv I w x V at hs
  change mvfderiv I b x V = mvfderiv I (d 1) x V+mvfderiv I (d 2) x V
  change _ = mvfderiv I (d 0) x V + mvfderiv I (d 1) x V at ht₁
  change _ = _ + mvfderiv I (d 2) x V at ht₂
  linarith only [hL,hs,ht₁,ht₂,hw]

/-- Uniform O(e_f) for radial derivatives of both actual spectral functions on the
shrinking ratio band. The same constant works before choosing the scale or point. -/
theorem original_radial_signed_spectrum_on_ratio_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c) :
    ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ ∀ δ ∈ Ioc 0 δ₀, ∃ F : ℝ, 11 ≤ F ∧
      ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
        let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
        let ν := potentialUnitNormal g f x
        (μ x 1+μ x 2)/μ x 0 ≤ 4*δ →
          |mvfderiv 𝓘(ℝ, E) (fun y => μ y 0) x ν| +
            |mvfderiv 𝓘(ℝ, E) (fun y => μ y 1+μ y 2) x ν| ≤ C*signedBandError (f x) := by
  obtain ⟨Fr,C,hFr,hC,hrows⟩ := original_radial_hodge_derivative_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude
  obtain ⟨γ,δ₀,hγ,hδ,hpatch⟩ := original_inner_ratio_top_domain_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol
  refine ⟨3*C,δ₀,by positivity,hδ,?_⟩
  intro δ hd
  obtain ⟨Fg,_,hgeo⟩ := hpatch δ hd
  refine ⟨max Fr Fg,hFr.trans (le_max_left _ _),?_⟩
  intro x hf hS μ ν hr
  have hx := (le_max_left _ _).trans hf
  have hp : 0 < normGradSqFun g f x := by linarith only [hn.2.2 x,hFr,hx,hS]
  obtain ⟨v,hv,ho,hdg,_,_⟩ := exists_frame_for_signedPrincipalSpectrum g hdim x ν
    (potentialUnitNormal_unit g f x hp)
  change v 0 = potentialUnitNormal g f x at hv
  obtain ⟨G⟩ := exists_potentialSynchronousFrameAt g f x hp (fun j => v j.succ)
    (fun j => by rw [← hv,ho]; exact ite_eq_right (Fin.succ_ne_zero j))
    (fun i j => by simpa only [Fin.succ_inj] using ho i.succ j.succ)
  obtain ⟨hgap,hdom⟩ := hgeo x ((le_max_right _ _).trans hf) hS hr
  have hdiag := G.hodge_center.trans hdg
  obtain ⟨hw,hb⟩ := intrinsic_signed_spectral_directional_derivatives g f hdim G hp ν hdiag
    (fun j hj => by linarith only [hgap j hj,hγ]) (hdom v G hdg)
  rw [hw,hb]
  have h := abs_add_le (mvfderiv 𝓘(ℝ, E)
    (fun y => horizontalHodgeSectionalMatrix g G.horizontal y 1 1) x ν)
    (mvfderiv 𝓘(ℝ, E) (fun y => horizontalHodgeSectionalMatrix g G.horizontal y 2 2) x ν)
  linarith only [h,hrows x hx hS _ G 0 0,hrows x hx hS _ G 1 1,hrows x hx hS _ G 2 2]

end RicciFlow.VolumeDichotomy
