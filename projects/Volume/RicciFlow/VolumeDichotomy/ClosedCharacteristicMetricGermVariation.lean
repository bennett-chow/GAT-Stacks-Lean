/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicMetricGermExtension
import DifferentialGeometry.Geometry.Comparison.Variation.Curve.SmoothCurveGerm
import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.CurvatureCommutation
import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.ChainRule

/-! # The local variational equation for an actual characteristic map

Only the germ of the map and its velocity at the time in question are
used. Covariant derivatives commute in a finite-order two-parameter
variation realizing this germ. No global diffeomorphism is introduced.
-/
noncomputable section
open Set Filter Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The spatial differential of a local negative-velocity characteristic
obeys the genuine covariant variational equation. The velocity is needed
only at the fixed time, on a spatial germ around the initial point. -/
theorem characteristic_covDeriv_pushforward_of_velocity_germ
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (Φ : ℝ → M → M)
    (t : ℝ) (x : M) (v : TangentSpace I x)
    (hΦ : ContMDiffAt (𝓘(ℝ).prod I) I ∞ (Function.uncurry Φ) (t, x))
    (hode : ∀ᶠ y in 𝓝 x, HasMFDerivAt 𝓘(ℝ) I (fun r => Φ r y) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-(X (Φ t y))))) :
    covDerivAlong (I := I) g (fun r => Φ r x)
      (fun r => mfderiv I I (Φ r) x v) t =
      -((LeviCivita g) (X : ∀ y, TangentSpace I y) (Φ t x)
        (mfderiv I I (Φ t) x v)) := by
  obtain ⟨c,hc,hc0,hcd⟩ := exists_contMDiffAt_hasMFDerivAt_of_tangent (I := I) x v
  have hcvel : mfderiv 𝓘(ℝ) I c 0 (constantModelVectorField (1 : ℝ) 0) = v := by
    rw [hcd.mfderiv,hc0]
    simp only [constantModelVectorField,tangentSpaceModelContinuousLinearEquiv_symm_apply]
    change (1 : ℝ) • v = v
    exact one_smul ℝ v
  let F (p : ℝ × ℝ) := Φ p.1 (c p.2)
  have hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ F (t, 0) := by
    rw [modelWithCornersSelf_prod,← chartedSpaceSelf_prod]
    have hp : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod I) ∞
        (fun p : ℝ × ℝ => (p.1,c p.2)) (t, 0) :=
      contMDiffAt_fst.prodMk (hc.comp (t, 0) contMDiffAt_snd)
    exact hΦ.comp_of_eq hp (by rw [hc0])
  obtain ⟨δ,hδ,G,hG,hGF⟩ := characteristic_exists_global_finite_variation_germ
    (hF.of_le (show (8 : WithTop ℕ∞) ≤ ∞ by simp))
  let B := Ioo (t-δ) (t+δ) ×ˢ Ioo (-δ) δ
  have hB : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have htδ : t ∈ Ioo (t-δ) (t+δ) := by constructor <;> linarith
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := by constructor <;> linarith
  have eqnear (p : ℝ × ℝ) (hp : p ∈ B) : G =ᶠ[𝓝 p] F := by
    filter_upwards [hB.mem_nhds hp] with z hz using hGF hz
  have hGprod := hG
  rw [modelWithCornersSelf_prod,← chartedSpaceSelf_prod] at hGprod
  have hvar : IsSmoothVariation (I := I) (Function.curry G) := hGprod
  have hΦnear : ∀ᶠ q in 𝓝 t, MDifferentiableAt I I (Φ q) x := by
    have hh : ∀ᶠ p in 𝓝 (t,x),
        ContMDiffAt (𝓘(ℝ).prod I) I 2 (Function.uncurry Φ) p :=
      (contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp
      (hΦ.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp))
    have incl : Tendsto (fun q : ℝ => (q,x)) (𝓝 t) (𝓝 (t, x)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [incl.eventually hh] with q hq
    exact (hq.comp x (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by norm_num)
  have hleft :
      (fun q => G (q, 0)) =ᶠ[𝓝 t] (fun q => Φ q x) := by
    filter_upwards [isOpen_Ioo.mem_nhds htδ] with q hq
    have hh := (eqnear (q, 0) ⟨hq,h0δ⟩).eq_of_nhds
    simpa only [F,hc0] using hh
  have hpush : ∀ᶠ q in 𝓝 t,
      (mfderiv 𝓘(ℝ) I (fun r => G (q,r)) 0 (constantModelVectorField (1 : ℝ) 0) : E) =
        (mfderiv I I (Φ q) x v : E) := by
    filter_upwards [isOpen_Ioo.mem_nhds htδ,hΦnear] with q hq hqd
    have heq : (fun r => G (q,r)) =ᶠ[𝓝 (0 : ℝ)] (fun r => Φ q (c r)) :=
      (eqnear (q, 0) ⟨hq,h0δ⟩).comp_tendsto
        (continuous_const.prodMk continuous_id).continuousAt
    rw [heq.mfderiv_eq]
    change (mfderiv 𝓘(ℝ) I ((Φ q) ∘ c) 0 (constantModelVectorField (1 : ℝ) 0) : E) = _
    have hqd' : MDifferentiableAt I I (Φ q) (c 0) := by rwa [hc0]
    rw [mfderiv_comp 0 hqd' hcd.mdifferentiableAt,
      ContinuousLinearMap.comp_apply,hcvel,hc0]
  have hL := covDerivAlong_congr_curve (I := I) g
    (fun q => mfderiv 𝓘(ℝ) I (fun r => G (q,r)) 0 (constantModelVectorField (1 : ℝ) 0))
    (fun q => mfderiv I I (Φ q) x v) hleft hpush
  have hcomm := congrFun (commute_ds_dt_intrinsic_shifted (I := I) g
    (Function.curry G) hvar 0) t
  have hcommE := congrArg (fun u : TangentSpace I (G (t, 0)) => (u : E)) hcomm
  have hpushEq :
      (fun q => (mfderiv 𝓘(ℝ) I (fun r => G (q,r)) 0
        (constantModelVectorField (1 : ℝ) 0) : E)) =ᶠ[𝓝 t]
      (fun q => (mfderiv I I (Φ q) x v : E)) := hpush
  have hccont : Tendsto c (𝓝 0) (𝓝 x) := by
    rw [← hc0]
    exact hc.continuousAt
  have hsec : ∀ᶠ r in 𝓝 (0 : ℝ),
      mfderiv 𝓘(ℝ) I (fun q => G (q,r)) t
        (constantModelVectorField (1 : ℝ) t) = -(X (G (t,r))) := by
    filter_upwards [isOpen_Ioo.mem_nhds h0δ,hccont.eventually hode] with r hr hrd
    have heq : (fun q => G (q,r)) =ᶠ[𝓝 t] (fun q => Φ q (c r)) :=
      (eqnear (t,r) ⟨htδ,hr⟩).comp_tendsto
        (continuous_id.prodMk continuous_const).continuousAt
    have hp : G (t,r) = Φ t (c r) := (eqnear (t,r) ⟨htδ,hr⟩).eq_of_nhds
    rw [heq.mfderiv_eq,hrd.mfderiv,hp]
    change (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-(X (Φ t (c r)))))
      (constantModelVectorField (1 : ℝ) t) = -(X (Φ t (c r)))
    simp [constantModelVectorField,tangentSpaceModelContinuousLinearEquiv_symm_apply]
  have hR : (covDerivAlong (I := I) g (fun r => G (t,r))
      (fun r => mfderiv 𝓘(ℝ) I (fun q => G (q,r)) t (constantModelVectorField (1 : ℝ) t)) 0 : E) =
      (-((LeviCivita g) (X : ∀ y, TangentSpace I y) (Φ t x)
        (mfderiv I I (Φ t) x v)) : E) := by
    rw [covDerivAlong_congr_of_eventuallyEq (I := I) g (fun r => G (t,r)) hsec]
    have hneg : (fun r => -(X (G (t,r)))) = (fun r => (-1 : ℝ) • X (G (t,r))) := by
      funext r
      rw [neg_one_smul]
    rw [hneg,covDerivAlong_smul]
    have incl : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) 8 (fun r : ℝ => (t,r)) :=
      (show ContDiff ℝ 8 (fun r : ℝ => (t,r)) from
        contDiff_const.prodMk contDiff_id).contMDiff
    have hcurve : ContMDiffAt 𝓘(ℝ) I 1 (fun r => G (t,r)) 0 :=
      ((hG.comp incl).contMDiffAt).of_le (by norm_num)
    have heq := covDerivAlong_eq_leviCivita_of_eventuallyEq (I := I) g (fun r => G (t,r)) 0
      hcurve X.mdifferentiableAt (Eventually.of_forall fun _ => rfl)
    rw [heq,neg_one_smul]
    have act (y z : M) (hyz : y = z) (u : TangentSpace I y) (w : TangentSpace I z)
        (huw : (u : E) = (w : E)) :
        (-((LeviCivita g) (X : ∀ p, TangentSpace I p) y u) : E) =
          (-((LeviCivita g) (X : ∀ p, TangentSpace I p) z w) : E) := by
      subst z
      have he : u = w := huw
      rw [he]
    simpa only [constantModelVectorField,tangentSpaceModelContinuousLinearEquiv_symm_apply]
      using act (G (t, 0)) (Φ t x) hleft.eq_of_nhds
        (mfderiv 𝓘(ℝ) I (fun r => G (t,r)) 0 (constantModelVectorField (1 : ℝ) 0))
        (mfderiv I I (Φ t) x v) hpushEq.eq_of_nhds
  exact hL.symm.trans (hcommE.trans hR)

end RicciFlow.VolumeDichotomy
