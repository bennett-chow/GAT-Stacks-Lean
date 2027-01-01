/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.OrderedFlowIntegration
import RicciFlow.Geometry.LieGroup.CoframeCoverNilpotent
import RicciFlow.Geometry.Metric.CoframeIsometry
import RicciFlow.Algebra.Lie.BilinearBracket
import RicciFlow.Algebra.Lie.NegBracketEquiv

/-! # Nilpotence of a complete small coframe's actual coefficient bracket

Complete inverse fields construct the genuine transformation group. Its
inverse orbit covering and the unchanged coframe metric supply the small-log
criterion. Exact negation then transfers nilpotence back to the original
coefficient bracket, without changing its norm or assuming an integration.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Manifold DifferentialGeometry DifferentialGeometry.Analysis.ODE LieGroup
open scoped Topology ContDiff Manifold ENNReal
namespace ContinuousLinearMap
variable {Q E F H M ι : Type*}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [PreconnectedSpace M]

/-- A complete smooth Lie coframe of diameter at most two and sufficiently
small original coefficient bracket has a nilpotent coefficient Lie algebra.
The actual integrating group and small logarithms are constructed in the proof. -/
theorem isNilpotent_of_small_complete_coframe
    (B : E →L[ℝ] E →L[ℝ] E)
    (hskew : ∀ u v, B u v = -B v u)
    (hjac : ∀ u v w, B (B u v) w + B (B v w) u + B (B w u) v = 0)
    (f : ι → PartialDiffeomorph I 𝓘(ℝ, Q) M Q ∞)
    (hcover : ∀ y : M, ∃ i, y ∈ (f i).source)
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (omega : ∀ y : M, TangentSpace I y ≃L[ℝ] E)
    (homega : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => (⟨x, (omega x).toContinuousLinearMap⟩ : Bundle.TotalSpace (F →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] E))))
    (hinverse : ∀ i, ∀ y ∈ (f i).target, (theta y).IsInvertible)
    (hf : ∀ i, ∀ y ∈ (f i).source,
      (theta (f i y)).comp (mfderiv I 𝓘(ℝ, Q) (f i) y) =
        (omega y).toContinuousLinearMap)
    (hMC : ∀ i, ∀ y ∈ (f i).target, ∀ a b : Q,
      fderiv ℝ theta y a b - fderiv ℝ theta y b a + B (theta y a) (theta y b) = 0)
    (hcomplete : ∀ v : E, ∀ y : M, ∃ γ : ℝ → M, γ 0 = y ∧
      IsMIntegralCurve γ (fun z => (omega z).symm v))
    (hsmall : ‖B‖ ≤ min (1 / 4096)
      (InnerProductSpace.operatorExpRadius (Module.finrank ℝ E) / 64))
    (hdiam : ∀ x y : M, riemannianEDistOf (SmoothRiemannianMetric.ofCoframe omega homega)
      x y ≤ ENNReal.ofReal 2) (p₀ : M) :
    letI := B.lieRingOfSkewJacobi hskew hjac
    LieRing.IsNilpotent E := by
  classical
  let b := Module.finBasis ℝ E
  let hb := fun i => hcomplete (b i)
  let V := fun i y => (omega y).symm (b i)
  let hV := fun i => LocalCoframe.contMDiff_inverse_coframe_of_charts
    f hcover theta htheta omega hinverse hf (b i)
  let G := orderedFlowSubgroup V hV hb Finset.univ.toList
  obtain ⟨t, ht⟩ := LocalCoframe.exists_orderedFlow_coframe_lieGroup
    f hcover theta htheta omega hinverse hf B hMC b hb p₀
  let _ : TopologicalSpace G := t
  obtain ⟨c, hc⟩ := ht
  let _ : ChartedSpace E G := c
  obtain ⟨hLie, hrest⟩ := hc
  let _ := hLie
  obtain ⟨hT2, hconn, hcov, hlocal, hform, hbracket⟩ := hrest
  let _ := hT2
  let _ := hconn
  let _ : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  let negE : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  let omegaNeg := fun x => (omega x).trans negE.toContinuousLinearEquiv
  have hneg := contMDiff_coframe_postcomp omega homega negE.toContinuousLinearEquiv
  let p : G → M := fun g => ((g⁻¹ : G) : M ≃ₜ M) p₀
  let Γ := MulAction.stabilizer G p₀
  have hfiber (g : G) : g ∈ Γ ↔ p g = p 1 := by
    change g • p₀ = p₀ ↔ g⁻¹ • p₀ = (1 : G)⁻¹ • p₀
    rw [inv_one, one_smul, inv_smul_eq_iff]
    exact eq_comm
  have hcoeff (g : G) : (omegaNeg (p g)).toContinuousLinearMap.comp
      (mfderiv 𝓘(ℝ, E) I p g) =
        (leftTranslateTangentEquiv (I := 𝓘(ℝ, E)) g).symm.toContinuousLinearMap := by
    ext w
    exact hform g w
  have hB : tangentBracket (I := 𝓘(ℝ, E)) (G := G) = -B := by
    ext u v
    exact hbracket u v
  have hnormB : ‖tangentBracket (I := 𝓘(ℝ, E)) (G := G)‖ = ‖B‖ :=
    (congrArg (fun T : E →L[ℝ] E →L[ℝ] E => ‖T‖) hB).trans (norm_neg B)
  have hnil := isNilpotent_of_bounded_coframe_cover p hlocal.contMDiff hcov
    omegaNeg hneg hcoeff Γ hfiber (by rw [hnormB]; exact hsmall) (by
      intro q
      rw [SmoothRiemannianMetric.ofCoframe_postcomp_linearIsometryEquiv omega homega negE]
      exact hdiam q (p 1))
  let _ := B.lieRingOfSkewJacobi hskew hjac
  let _ := B.lieAlgebraOfSkewJacobi hskew hjac
  let A : E ≃ₗ[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G := LinearEquiv.refl ℝ E
  have hA : ∀ u v, A ⁅u, v⁆ = -⁅A u, A v⁆ := by
    intro u v
    change B u v = -⁅A u, A v⁆
    rw [hbracket, neg_neg]
    rfl
  exact (A.toLieEquivOfNegBracket hA).nilpotent_iff_equiv_nilpotent.mpr hnil.1

end ContinuousLinearMap
