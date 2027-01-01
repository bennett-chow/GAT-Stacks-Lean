/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedGapFirstOrderExterior
import RicciFlow.VolumeDichotomy.SignedBandRadialBounds

import RicciFlow.VolumeDichotomy.SignedRadialSpectralValues
import RicciFlow.VolumeDichotomy.SignedIntrinsicCoreGerm
import RicciFlow.VolumeDichotomy.SignedInnerTopDomain

/-! # Uniform physical gradient bounds on the intrinsic inner ratio band -/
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

omit [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)] in
/-- Orthonormal component estimates for all four directions give a physical
gradient bound for an arbitrary real field. -/
private theorem grad_bound_four_components (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (u : M → ℝ) (x : M) (v : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (ho : ∀ i j, g.inner x (v i) (v j) = if i = j then 1 else 0)
    {K : ℝ} (hK : 0 ≤ K) (h : ∀ i, |mvfderiv 𝓘(ℝ, E) u x (v i)| ≤ K) :
    Real.sqrt (normGradSqFun g u x) ≤ 2*K := by
  have hs : normGradSqFun g u x ≤ 4*K^2 := by
    change g.inner x (gradFun g u x) (gradFun g u x) ≤ _
    rw [inner_gradFun_self_eq_sum_sq g u x v ho]
    calc _ ≤ ∑ _i : Fin 4, K^2 := by
           apply Finset.sum_le_sum
           intro i _
           simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hK).2 (h i)
         _ = _ := by norm_num
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [hs]⟩

/-- The physical gradients of both actual curvature scalars are uniformly bounded
on the inner ratio band, through every lower tie. The bound precedes the choice of
scale. It applies to any smooth representatives agreeing with the two scalar germs. -/
theorem original_signed_spectral_gradients_on_ratio_of_zero_avr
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
        (μ x 1+μ x 2)/μ x 0 ≤ 4*δ →
        ∀ w b : M → ℝ, w =ᶠ[𝓝 x] (fun y => μ y 0) → b =ᶠ[𝓝 x] (fun y => μ y 1+μ y 2) →
          Real.sqrt (normGradSqFun g w x)+Real.sqrt (normGradSqFun g b x) ≤ C := by
  obtain ⟨Fr,C,hFr,hC,hrows⟩ := original_synchronous_hodge_first_derivative_bound_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  obtain ⟨γ,δ₀,hγ,hδ,hpatch⟩ := original_inner_ratio_top_domain_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol
  refine ⟨6*C,δ₀,by positivity,hδ,?_⟩
  intro δ hd
  obtain ⟨Fg,_,hgeo⟩ := hpatch δ hd
  refine ⟨max Fr Fg,hFr.trans (le_max_left _ _),?_⟩
  intro x hf hS μ hr w b hwe hbe
  have hx := (le_max_left _ _).trans hf
  have hp : 0 < normGradSqFun g f x := by linarith only [hn.2.2 x,hFr,hx,hS]
  obtain ⟨v,hv,ho,hdg,_,_⟩ := exists_frame_for_signedPrincipalSpectrum g hdim x _
    (potentialUnitNormal_unit g f x hp)
  change v 0 = potentialUnitNormal g f x at hv
  obtain ⟨G⟩ := exists_potentialSynchronousFrameAt g f x hp (fun j => v j.succ)
    (fun j => by rw [← hv,ho]; exact ite_eq_right (Fin.succ_ne_zero j))
    (fun i j => by simpa only [Fin.succ_inj] using ho i.succ j.succ)
  obtain ⟨hgap,hdom⟩ := hgeo x ((le_max_right _ _).trans hf) hS hr
  have hdiag := G.hodge_center.trans hdg
  have hd' (i : Fin 4) := intrinsic_signed_spectral_directional_derivatives g f hdim G hp (v i)
    hdiag (fun j hj => by linarith only [hgap j hj,hγ]) (hdom v G hdg)
  have hentry (i : Fin 4) := hrows x hx hS _ G (v i) (by simpa using ho i i)
  have hw (i : Fin 4) : |mvfderiv 𝓘(ℝ, E) w x (v i)| ≤ C := by
    rw [DifferentialGeometry.PDE.RicciFlow.mvfderiv_eventuallyEq_congr _ hwe,(hd' i).1]
    exact hentry i 0 0
  have hb (i : Fin 4) : |mvfderiv 𝓘(ℝ, E) b x (v i)| ≤ 2*C := by
    rw [DifferentialGeometry.PDE.RicciFlow.mvfderiv_eventuallyEq_congr _ hbe,(hd' i).2]
    exact (abs_add_le _ _).trans ((add_le_add (hentry i 1 1) (hentry i 2 2)).trans_eq (by ring))
  linarith only [grad_bound_four_components g w x v ho hC.le hw,
    grad_bound_four_components g b x v ho (by positivity) hb]

end RicciFlow.VolumeDichotomy
