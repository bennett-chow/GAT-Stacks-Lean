/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalGeneratorContinuity
import RicciFlow.Analysis.Heat.Evolving.NormalKernelSpatialSmooth
import RicciFlow.Analysis.Parabolic.FiniteAdjointPairing
import RicciFlow.Analysis.Heat.Evolving.ReverseAdjointCoefficients

/-!
# Duality of the actual constructed forward and reverse evolutions

Both factors are the constructed continuous-data solutions. The reverse
potential is the actual negative volume rate. Every finite pairing input is
provided by the construction, including for merely continuous endpoint data.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

/-- The constructed forward heat evolution and the constructed reverse
adjoint potential evolution are dual for the actual changing volume. Both
original endpoint data are only continuous. -/
theorem NormalParametrixAtlas.continuousDataSolution_adjoint_duality
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g (fun _ _ => 0) J₀ J)
    (dR : NormalParametrixAtlas b (fun r => g (-r))
      (fun r x => -((1 / 2) * traceTimeDerivMetric I g (-r) x))
      (Neg.neg ⁻¹' J₀) (Neg.neg ⁻¹' J)) {N : ℕ}
    (hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s t : ℝ} (hs : s ∈ Icc a z) (ht : t ∈ Icc a z) (hst : s < t)
    (φ ψ : M → ℝ) (hφ : Continuous φ) (hψ : Continuous ψ) :
    (∫ x, d.continuousDataSolution b q₀ g (fun _ _ => 0) N a z s t φ x * ψ x
      ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) =
    ∫ y, φ y * dR.continuousDataSolution b q₀ (fun r => g (-r))
      (fun r x => -((1 / 2) * traceTimeDerivMetric I g (-r) x)) N (-z) (-a) (-t) (-s) ψ y
      ∂riemannianVolumeMeasure (I := I) (M := M) (g s) := by
  let gR := fun r => g (-r)
  let QR := fun r x => -((1 / 2) * traceTimeDerivMetric I g (-r) x)
  have hgR := contMDiffOn_reverse_metric g hg
  have hQR := contMDiffOn_reverse_adjoint_potential q₀ g hJ₀ hg
  have hJ₀R : IsOpen (Neg.neg ⁻¹' J₀) := hJ₀.preimage continuous_neg
  have hJR : IsOpen (Neg.neg ⁻¹' J) := hJ.preimage continuous_neg
  have hKR : Icc (-z) (-a) ⊆ Neg.neg ⁻¹' J := by
    intro r hr
    exact hKJ ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hJJR : Neg.neg ⁻¹' J ⊆ Neg.neg ⁻¹' J₀ := fun _ hr => hJJ₀ hr
  have htR : -t ∈ Icc (-z) (-a) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hta : -t < -a := by linarith [hs.1]
  have hsz : s < z := hst.trans_le ht.2
  let u := fun r => d.continuousDataSolution b q₀ g (fun _ _ => 0) N a z s r φ
  let w := fun r => dR.continuousDataSolution b q₀ gR QR N (-z) (-a) (-t) r ψ
  let v := fun r => w (-r)
  let du := fun r => laplacianSubPotential (g r) (fun _ => 0) (u r)
  let dw := fun r => laplacianSubPotential (gR r) (QR r) (w r)
  let dv := fun r x => -dw (-r) x
  have hU := d.continuousDataSolution_isPotentialHeatSolution b q₀ g hJ₀ hJ hg
    (fun _ _ => 0) contMDiffOn_const hN hKJ hJJ₀ hs hsz φ hφ
  have hW := dR.continuousDataSolution_isPotentialHeatSolution b q₀ gR hJ₀R hJR hgR
    QR hQR hN hKR hJJR htR hta ψ hψ
  have hdu0 := d.continuousDataSolution_generator_continuous b q₀ g hJ₀ hJ hg
    (fun _ _ => 0) contMDiffOn_const hN hKJ hJJ₀ hs hsz φ hφ
  have hdw0 := dR.continuousDataSolution_generator_continuous b q₀ gR hJ₀R hJR hgR
    QR hQR hN hKR hJJR htR hta ψ hψ
  have hmaps (r : ℝ) (hr : r ∈ Ioo s t) : -r ∈ Ioo (-t) (-a) :=
    ⟨by linarith [hr.2], by linarith [hr.1, hs.1]⟩
  have hneg : Continuous (fun p : ℝ × M => (-p.1, p.2)) :=
    continuous_fst.neg.prodMk continuous_snd
  have hv : ContinuousOn (Function.uncurry v) (Icc s t ×ˢ univ) :=
    hW.continuous.comp hneg.continuousOn (fun p hp =>
      ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1, hs.1]⟩, hp.2⟩)
  have hdv : ContinuousOn (Function.uncurry dv) (Ioo s t ×ˢ univ) :=
    (hdw0.comp hneg.continuousOn (fun p hp =>
      ⟨⟨(hmaps p.1 hp.1).1, (hmaps p.1 hp.1).2.le⟩, hp.2⟩)).neg
  have hv' (r : ℝ) (hr : r ∈ Ioo s t) (x : M) :
      HasDerivAt (fun l => v l x) (dv r x) r := by
    have h := (hW.equation (-r) (hmaps r hr) x).comp r (hasDerivAt_neg r)
    convert h using 1 <;> first | rfl | simp only [dv, dw, w, mul_neg_one]
  have hsu (r : ℝ) (hr : r ∈ Ioo s t) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u r) :=
    d.continuousDataSolution_contMDiff_space b q₀ g hJ₀ hJ hg (fun _ _ => 0)
      contMDiffOn_const hN hKJ hJJ₀ hs ⟨hs.1.trans hr.1.le, hr.2.le.trans ht.2⟩ hr.1 φ hφ
  have hsv (r : ℝ) (hr : r ∈ Ioo s t) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (v r) :=
    dR.continuousDataSolution_contMDiff_space b q₀ gR hJ₀R hJR hgR QR hQR hN hKR hJJR htR
      ⟨by linarith [hr.2, ht.2], (hmaps r hr).2.le⟩ (hmaps r hr).1 ψ hψ
  have hp := heat_adjoint_pairing_eq_endpoints_finite g hg hst.le
    (fun r hr => hJJ₀ (hKJ ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩)) u v du dv
    (hU.continuous.mono (Set.prod_mono (Icc_subset_Icc le_rfl ht.2) Subset.rfl)) hv
    (hdu0.mono (Set.prod_mono (fun r hr => ⟨hr.1, hr.2.le.trans ht.2⟩) Subset.rfl)) hdv
    (fun r hr => hU.equation r ⟨hr.1, hr.2.trans_le ht.2⟩) hv' hsu hsv
    (fun r _ x => by simp only [du, laplacianSubPotential, zero_mul, sub_zero])
    (fun r _ x => by
      dsimp only [dv, dw, gR, QR, v]
      simp only [neg_neg]
      dsimp only [laplacianSubPotential]
      ring)
  calc
    _ = ∫ x, u t x * v t x ∂riemannianVolumeMeasure (I := I) (M := M) (g t) := by
      apply integral_congr_ae
      filter_upwards with x
      change u t x * ψ x = u t x * w (-t) x
      rw [show w (-t) x = ψ x from hW.initial x]
    _ = _ := hp
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      change u s y * v s y = φ y * v s y
      rw [show u s y = φ y from hU.initial y]

end HeatParametrix
