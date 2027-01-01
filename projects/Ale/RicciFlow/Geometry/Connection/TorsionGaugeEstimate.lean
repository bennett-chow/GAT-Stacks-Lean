/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.InnerProductSpace.OrderedBilinearNorm
import RicciFlow.Geometry.Connection.TorsionGauge
import RicciFlow.Geometry.Connection.GaugeFrame
import RicciFlow.Geometry.Hodge.FrameGaffney

/-! # Actual torsion residual bounds under a smooth gauge

The correction equation uses the alternation of the actual induced connection
on endomorphisms. The new norm uses the actual pulled-back metric and inverse
frame. Projection and correction-solver estimates are independent inputs to
the later iteration and are not assumed here.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry
open ContinuousLinearMap HomConnectionGen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι]

/-- The established torsion norm is exactly the full ordered tensor norm,
with neither an alternating normalization nor an ambient operator norm. -/
theorem Geometry.Hodge.Frame.orderedTorsionNorm_eq_orderedBilinearNorm
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    orderedTorsionNorm g D X x =
      orderedBilinearNorm (g.inner x) (fun i => X i x) (D.torsion x) := rfl

variable [T2Space M] [DecidableEq ι]

/-- Sharp pointwise old- and new-metric residual bounds for the actual
connection φ⁻¹Dφ. Here φ=id+σ, the derivative correction is d'_Dσ=−T₁+R,
and the comparison tensor in the new frame is φ⁻¹T₀(φ·,φ·). -/
theorem torsion_gauge_residual_bounds
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X Y : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) univ)
    (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))))
    (σ : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (hφσ : ∀ x, (φ x).toContinuousLinearMap = ContinuousLinearMap.id ℝ _ + σ x)
    (x : M)
    (horth : ∀ i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hY : ∀ i, Y i x = (φ x).symm (X i x))
    (T₀ T₁ R : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (hT : ∀ v w, D.torsion x v w = T₀ v w + T₁ v w)
    (hcorr : ∀ v w,
      (homBundleCovariantDerivativeGen I M E (TangentSpace I)
        E (TangentSpace I) D D σ x v) w -
      (homBundleCovariantDerivativeGen I M E (TangentSpace I)
        E (TangentSpace I) D D σ x w) v = -T₁ v w + R v w)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (hsmall : ∀ v, Real.sqrt (g.inner x (σ x v) (σ x v)) ≤
      δ * Real.sqrt (g.inner x v v)) :
    let D' := CovariantDerivative.pullbackFiberwiseLinearEquiv
      (fun x => (φ x).toLinearEquiv)
      (hφ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ from by simp)).clm_bundle_map D
    let J := (compL ℝ (TangentSpace I x) (TangentSpace I x) (TangentSpace I x)
      (φ x).symm.toContinuousLinearMap).comp
      (T₀.bilinearComp (φ x).toContinuousLinearMap (φ x).toContinuousLinearMap)
    orderedBilinearNorm (g.inner x) (fun i => X i x) (D'.torsion x - T₀) ≤
        (δ * orderedBilinearNorm (g.inner x) (fun i => X i x) T₁ +
          orderedBilinearNorm (g.inner x) (fun i => X i x) R) / (1 - δ) ∧
      orderedBilinearNorm ((g.gaugeMetric φ hφ).inner x) (fun i => Y i x)
        (D'.torsion x - J) ≤
        (((1 + δ) / (1 - δ) ^ 2) - 1) *
          orderedBilinearNorm (g.inner x) (fun i => X i x) T₀ +
          (δ * orderedBilinearNorm (g.inner x) (fun i => X i x) T₁ +
            orderedBilinearNorm (g.inner x) (fun i => X i x) R) / (1 - δ) ^ 2 ∧
      Geometry.Hodge.Frame.orderedTorsionNorm (g.gaugeMetric φ hφ) D' Y x ≤
        ((1 + δ) / (1 - δ) ^ 2) *
          orderedBilinearNorm (g.inner x) (fun i => X i x) T₀ +
          (δ * orderedBilinearNorm (g.inner x) (fun i => X i x) T₁ +
            orderedBilinearNorm (g.inner x) (fun i => X i x) R) / (1 - δ) ^ 2 := by
  let hφ₁ := hφ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ from by simp)
  let D' := CovariantDerivative.pullbackFiberwiseLinearEquiv
    (fun x => (φ x).toLinearEquiv) hφ₁.clm_bundle_map D
  let b := hframe.toBasisAt (mem_univ x)
  have hb (i) : b i = X i x := IsLocalFrameOn.toBasisAt_coe _ _ _
  have hbf : (b : ι → TangentSpace I x) = fun i => X i x := funext hb
  have horthb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    simpa only [hb] using horth
  have hclose (v : TangentSpace I x) :
      Real.sqrt (g.inner x (φ x v - v) (φ x v - v)) ≤
        δ * Real.sqrt (g.inner x v v) := by
    have heq : φ x v - v = σ x v := by
      change (φ x).toContinuousLinearMap v - v = _
      rw [hφσ]
      simp only [add_apply, ContinuousLinearMap.id_apply, add_sub_cancel_left]
    simpa only [heq] using hsmall v
  have hactual (v w : TangentSpace I x) :
      D'.torsion x v w = T₀ v w + T₁ v w + (φ x).symm (-T₁ v w + R v w) := by
    rw [CovariantDerivative.torsion_pullbackFiberwiseLinearEquiv_of_eq_id_add
      D φ hφ₁ σ hφσ, hT, hcorr]
  have hh := orderedBilinearNorm_gauge_residual_le (g.inner x) b horthb
    (φ x) (D'.torsion x) T₀ T₁ R hδ0 hδ hclose hactual
  have hg : (g.gaugeMetric φ hφ).inner x =
      (g.inner x).bilinearComp (φ x).toContinuousLinearMap (φ x).toContinuousLinearMap := by
    ext v w
    rfl
  constructor
  · simpa only [hbf] using hh.1
  constructor
  · simpa only [hbf, hg, hY] using hh.2
  let J := (compL ℝ (TangentSpace I x) (TangentSpace I x) (TangentSpace I x)
    (φ x).symm.toContinuousLinearMap).comp
    (T₀.bilinearComp (φ x).toContinuousLinearMap (φ x).toContinuousLinearMap)
  have htri := orderedBilinearNorm_add_le
    ((g.inner x).bilinearComp (φ x).toContinuousLinearMap (φ x).toContinuousLinearMap)
    (fun i => (φ x).symm (b i)) (D'.torsion x - J) J
  rw [sub_add_cancel, orderedBilinearNorm_gauge_transport] at htri
  have htotal := htri.trans (add_le_add hh.2 le_rfl)
  have hring :
      ((((1 + δ) / (1 - δ) ^ 2) - 1) * orderedBilinearNorm (g.inner x) b T₀ +
        (δ * orderedBilinearNorm (g.inner x) b T₁ +
          orderedBilinearNorm (g.inner x) b R) / (1 - δ) ^ 2) +
          orderedBilinearNorm (g.inner x) b T₀ =
      ((1 + δ) / (1 - δ) ^ 2) * orderedBilinearNorm (g.inner x) b T₀ +
        (δ * orderedBilinearNorm (g.inner x) b T₁ +
          orderedBilinearNorm (g.inner x) b R) / (1 - δ) ^ 2 := by ring
  rw [hring] at htotal
  simpa only [Geometry.Hodge.Frame.orderedTorsionNorm_eq_orderedBilinearNorm,
    hbf, hg, hY] using htotal

end DifferentialGeometry
