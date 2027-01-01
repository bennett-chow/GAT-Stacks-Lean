/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalPotentialAdjointReciprocity
import RicciFlow.Analysis.Heat.Evolving.VolumeRateWithinSmooth

/-!
# The actual adjoint equation of the corrected heat kernel

Reciprocity with the constructed reverse potential kernel supplies smoothness
in the earlier spatial variable and the genuine earlier-time derivative,
including the earliest endpoint of the original closed slab.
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

/-- The same original corrected kernel is smooth in its earlier spatial
variable at every original positive time gap, including both outer endpoints. -/
theorem NormalParametrixAtlas.correctedKernel_potential_contMDiff_earlier_space
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J)
    (dR : NormalParametrixAtlas b (fun r => g (-r))
      (fun r x => Q (-r) x - (1 / 2) * traceTimeDerivMetric I g (-r) x)
      (Neg.neg ⁻¹' J₀) (Neg.neg ⁻¹' J)) {N : ℕ}
    (hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s t : ℝ} (hs : s ∈ Icc a z) (ht : t ∈ Icc a z) (hst : s < t)
    (x : M) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y =>
      d.correctedKernel b q₀ g Q N a z s (t, y, x)) := by
  let gR := fun r => g (-r)
  let QR := fun r x => Q (-r) x - (1 / 2) * traceTimeDerivMetric I g (-r) x
  have hgR := contMDiffOn_reverse_metric g hg
  have hQR := contMDiffOn_reverse_potential_adjoint q₀ g hJ₀ hg Q hQ
  have hJ₀R : IsOpen (Neg.neg ⁻¹' J₀) := hJ₀.preimage continuous_neg
  have hJR : IsOpen (Neg.neg ⁻¹' J) := hJ.preimage continuous_neg
  have hKR : Icc (-z) (-a) ⊆ Neg.neg ⁻¹' J := by
    intro r hr
    exact hKJ ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hJJR : Neg.neg ⁻¹' J ⊆ Neg.neg ⁻¹' J₀ := fun _ hr => hJJ₀ hr
  have htR : -t ∈ Icc (-z) (-a) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsR : -s ∈ Icc (-z) (-a) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have htsR : -t < -s := by linarith
  have hsm := dR.correctedKernel_contMDiff_space b q₀ gR hJ₀R hJR hgR QR hQR hN
    hKR hJJR htR hsR htsR x
  apply hsm.congr
  intro y
  exact d.correctedKernel_potential_adjoint_reciprocity b q₀ g hJ₀ hJ hg Q hQ dR hN hKJ hJJ₀
    hs ht hst y x

/-- The actual earlier-time derivative is the original endpoint-safe adjoint
operator. The derivative is within the original interval from the earliest
time to the fixed later time, so the original earliest endpoint is included. -/
theorem NormalParametrixAtlas.correctedKernel_potential_adjoint_hasDerivWithinAt
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J)
    (dR : NormalParametrixAtlas b (fun r => g (-r))
      (fun r x => Q (-r) x - (1 / 2) * traceTimeDerivMetric I g (-r) x)
      (Neg.neg ⁻¹' J₀) (Neg.neg ⁻¹' J)) {N : ℕ}
    (hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s t : ℝ} (hs : s ∈ Icc a z) (ht : t ∈ Icc a z) (hst : s < t)
    (y x : M) :
    HasDerivWithinAt (fun r => d.correctedKernel b q₀ g Q N a z r (t, y, x))
      (-laplacian (LeviCivita (g s)) (g s)
        (fun v => d.correctedKernel b q₀ g Q N a z s (t, v, x)) y -
        volumeRateWithin g a z s y * d.correctedKernel b q₀ g Q N a z s (t, y, x) +
        Q s y * d.correctedKernel b q₀ g Q N a z s (t, y, x))
      (Icc a t) s := by
  let gR := fun r => g (-r)
  let QR := fun r x => Q (-r) x - (1 / 2) * traceTimeDerivMetric I g (-r) x
  have hgR := contMDiffOn_reverse_metric g hg
  have hQR := contMDiffOn_reverse_potential_adjoint q₀ g hJ₀ hg Q hQ
  have hJ₀R : IsOpen (Neg.neg ⁻¹' J₀) := hJ₀.preimage continuous_neg
  have hJR : IsOpen (Neg.neg ⁻¹' J) := hJ.preimage continuous_neg
  have hKR : Icc (-z) (-a) ⊆ Neg.neg ⁻¹' J := by
    intro r hr
    exact hKJ ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hJJR : Neg.neg ⁻¹' J ⊆ Neg.neg ⁻¹' J₀ := fun _ hr => hJJ₀ hr
  have htR : -t ∈ Icc (-z) (-a) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsR : -s ∈ Icc (-z) (-a) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have htsR : -t < -s := by linarith
  have hta : -t < -a := by linarith [hs.1]
  have hN' : ((0 + 2 : ℕ) : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    simpa only [Nat.zero_add, Nat.cast_ofNat] using hN
  have hraw := (dR.correctedKernel_classical b q₀ gR hJ₀R hJR hgR QR hQR hN'
    hKR hJJR htR hta x).2 (-s) ⟨htsR, hsR.2⟩ y
  have hm : MapsTo (fun r : ℝ => -r) (Icc a t) (Icc (-t) (-a)) := by
    intro r hr
    exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hder := hraw.comp s (hasDerivAt_neg s).hasDerivWithinAt hm
  have he (r : ℝ) (hr : r ∈ Icc a z) (hrt : r < t) (v : M) :
      d.correctedKernel b q₀ g Q N a z r (t, v, x) =
        dR.correctedKernel b q₀ gR QR N (-z) (-a) (-t) (-r, x, v) :=
    d.correctedKernel_potential_adjoint_reciprocity b q₀ g hJ₀ hJ hg Q hQ dR hN
      hKJ hJJ₀ hr ht hrt v x
  have hnear : (fun r => d.correctedKernel b q₀ g Q N a z r (t, y, x))
      =ᶠ[𝓝[Icc a t] s] (fun r => dR.correctedKernel b q₀ gR QR N (-z) (-a) (-t) (-r, x, y)) := by
    filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hst)]
      with r hr hrt
    exact he r ⟨hr.1, hr.2.trans ht.2⟩ hrt y
  have hnew := hder.congr_of_eventuallyEq_of_mem hnear (show s ∈ Icc a t from ⟨hs.1, hst.le⟩)
  apply hnew.congr_deriv
  have hspace : (fun v => dR.correctedKernel b q₀ gR QR N (-z) (-a) (-t) (-s, x, v)) =
      (fun v => d.correctedKernel b q₀ g Q N a z s (t, v, x)) :=
    funext (fun v => (he s hs hst v).symm)
  dsimp only [gR, QR, laplacianSubPotential]
  simp only [neg_neg]
  rw [hspace, volumeRateWithin_eq_half_trace_of_smooth_collar g hJ₀ hg
    (show a < z by linarith [hs.1, ht.2]) (hKJ.trans hJJ₀) hs y]
  rw [← he s hs hst y]
  ring

end HeatParametrix
