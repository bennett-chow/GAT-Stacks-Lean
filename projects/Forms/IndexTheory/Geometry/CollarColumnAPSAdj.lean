import IndexTheory.Geometry.CollarAdjointProfile
import IndexTheory.Geometry.CollarOrientationFlip
import IndexTheory.Geometry.CollarModeColumnDataAdj
import IndexTheory.Geometry.CollarAPSCore

/-! # Actual adjoint APS boundary conditions for smooth collar columns -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry TopologicalSpace MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace IndexTheory

/-- The time-first product orientation commutes with orientation reversal. -/
theorem timeFirstOrientation_opposite {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3) :
    timeFirstOrientation h oY.opposite = (timeFirstOrientation h oY).opposite :=
  ManifoldOrientation.ext (timeFirstOrientation_opposite_orientation h oY)

namespace Collar
open SpectralEta ModeSeries
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

local notation "FormsY" => DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
  DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3
local notation "FormsC" => DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
  DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
  DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
  DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
  DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) 4

private theorem slices4_modeSeriesPlus_orientation {ι : Type*} {Ξ : ι → FormsY}
    {w : ι → ℝ} {a : ι → ℝ → ℝ} (hd : ModeData h Ξ w a)
    (oZ : ManifoldOrientation (𝓡 3) Y 3) (s : ℝ) :
    slices4 s (modeSeriesPlus h oY hd) = slices4 s (modeSeriesPlus h oZ hd) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact ContMDiffSection.ext fun y =>
      (hasSum_slices_modeSeriesPlus h oY hd s y).1.unique (hasSum_slices_modeSeriesPlus h oZ hd s y).1
  · exact ContMDiffSection.ext fun y =>
      (hasSum_slices_modeSeriesPlus h oY hd s y).2.1.unique (hasSum_slices_modeSeriesPlus h oZ hd s y).2.1
  · exact ContMDiffSection.ext fun y =>
      (hasSum_slices_modeSeriesPlus h oY hd s y).2.2.1.unique (hasSum_slices_modeSeriesPlus h oZ hd s y).2.2.1
  · exact ContMDiffSection.ext fun y =>
      (hasSum_slices_modeSeriesPlus h oY hd s y).2.2.2.unique (hasSum_slices_modeSeriesPlus h oZ hd s y).2.2.2

private theorem adjAPS_of_pair4_slices4_eq {ξ : FormsY} {lam : ℝ}
    (hξ : IsBEigen h oY ξ lam) {φ : FormsC}
    (hφ : φ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY.opposite)).plus)
    {F : ℝ → ℝ} {C : ℝ}
    (hf : (fun s => pair4 h ξ (slices4 s φ)) =ᶠ[𝓝 0] fun s => C * F s)
    (hF0 : lam < 0 → F 0 = 0) (hF1 : 0 ≤ lam → HasDerivAt F (-lam * F 0) 0) :
    (lam < 0 → pair4 h (slices4 0 φ) ξ = 0) ∧
      (0 ≤ lam → pair4 h ξ (normals4 0
        ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac φ)) = 0) := by
  have h0 : pair4 h ξ (slices4 0 φ) = C * F 0 := hf.eq_of_nhds
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · rw [pair4_comm, h0, hF0 hl, mul_zero]
  · have H := hasDerivAt_pair4_slices4 h oY.opposite (isBEigen_opposite h oY hξ) hφ 0
    have H2 : HasDerivAt (fun s => pair4 h ξ (slices4 s φ)) (C * (-lam * F 0)) 0 :=
      ((hF1 hl).const_mul C).congr_of_eventuallyEq hf
    have he := H.unique H2
    rw [timeFirstOrientation_opposite, signatureComplex4_dirac_opposite, h0] at he
    linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric (𝓡 4) M} {o : ManifoldOrientation (𝓡 4) M 4}
  {c : PartialDiffeomorph (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (𝓡 4) (Y × ℝ) M ∞}
  {χ : C^∞⟮ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯}
  {hχ : tsupport χ ⊆ c.source} {V : Set (Y × ℝ)}

/-- A pushed collar series built from the actual adjoint profiles satisfies the negative APS
 cut, including its Neumann zero mode, for the original tangential operator and metric. -/
theorem aps_neckPushT_adjColumn (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    {U : Set (Y × ℝ)} (hU : IsOpen U) (hχU : ∀ p ∈ U, χ p = 1)
    {R ε : ℝ} (hR : 0 < R) (hAU : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ U)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {P : ℝ → ℝ → ℝ} (hP0 : ∀ lam, lam < 0 → P lam 0 = 0)
    (hP1 : ∀ lam, 0 ≤ lam → HasDerivAt (P lam) (-lam * P lam 0) 0)
    (hPs : ∀ lam s, s < -R / 2 ∨ ε < s → P lam s = 0) {cE cO : evenSigIdx h oY → ℝ}
    (hdE : ModeData h (fun i => evenModeTuple (evenSigForm h oY i)) (evenSigEigenvalue h oY)
      (fun i s => cE i * P (evenSigEigenvalue h oY i) s))
    (hdO : ModeData h (fun i => oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))
      (evenSigEigenvalue h oY) (fun i s => cO i * P (evenSigEigenvalue h oY i) s)) :
    neckPushT c (modeSeriesPlus h oY.opposite hdE + modeSeriesPlus h oY.opposite hdO) ∈
      apsSquaredDomain h oY c χ hχ (Iio 0) := by
  have hUS : U ⊆ c.source := by
    intro p hp
    apply hχ
    apply subset_tsupport χ
    change χ p ≠ 0
    rw [hχU p hp]
    exact one_ne_zero
  set W := modeSeriesPlus h oY.opposite hdE + modeSeriesPlus h oY.opposite hdO with hWdef
  have hWp : W ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY.opposite)).plus :=
    add_mem (modeSeriesPlus_mem_plus h oY.opposite hdE) (modeSeriesPlus_mem_plus h oY.opposite hdO)
  have hWs : TupleNeckSupportedIn c V W :=
    TupleNeckSupportedIn.add c (tupleNeckSupportedIn_modeSeriesPlus h oY.opposite c hwS hwV hdE
        fun i s hs => by simp only [hPs _ s hs, mul_zero])
      (tupleNeckSupportedIn_modeSeriesPlus h oY.opposite c hwS hwV hdO fun i s hs => by
        simp only [hPs _ s hs, mul_zero])
  have hGp := collarPullT_mem_plus (hχ := hχ) hc.opposite hχV (neckPushT_mem_plus hc.opposite hWs hWp)
  obtain ⟨U0, V0, -, hV0, hU0, h0V0, hsub⟩ := generalized_tube_lemma (isCompact_univ (X := Y))
    (isCompact_singleton (x := (0 : ℝ))) hU (fun p hp => hAU ⟨mem_univ _,
      by rw [hp.2]; exact ⟨by linarith, le_rfl⟩⟩)
  have hslice : ∀ s ∈ V0, slices4 s (collarPullT c χ hχ (neckPushT c W)) = slices4 s W := by
    intro s hs
    have hpt : ∀ y : Y, ((y, s) : Y × ℝ) ∈ U := fun y => hsub ⟨hU0 (mem_univ y), hs⟩
    have e : ∀ {k : ℕ} (w : DifferentialForm (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (Y × ℝ) k),
        NeckSupported c w → slice s (collarPull c χ hχ (neckPush c w)) = slice s w := by
      intro k w hw
      ext y u
      rw [slice_apply_apply, slice_apply_apply,
        collarPull_neckPush_apply hw (hUS (hpt y)) (hχU _ (hpt y))]
    simp only [slices4, collarPullT, neckPushT, e _ hWs.1.neckSupported,
      e _ hWs.2.1.neckSupported, e _ hWs.2.2.1.neckSupported, e _ hWs.2.2.2.1.neckSupported]
  apply (mem_apsSquaredDomain h oY c χ hχ (Iio 0) _).mpr
  intro ξ lam hξ
  obtain ⟨C, hC⟩ := exists_pair4_slices4_column_eq h oY hdE hdO hξ
  have hf : (fun s => pair4 h ξ (slices4 s (collarPullT c χ hχ (neckPushT c W)))) =ᶠ[𝓝 0]
      fun s => C * P lam s := by
    filter_upwards [hV0.mem_nhds (h0V0 rfl)] with s hs
    rw [hslice s hs, hWdef, slices4_add,
      slices4_modeSeriesPlus_orientation h oY.opposite hdE oY,
      slices4_modeSeriesPlus_orientation h oY.opposite hdO oY, ← slices4_add, hC s]
  have ha := adjAPS_of_pair4_slices4_eq h oY hξ hGp hf (hP0 lam) (hP1 lam)
  exact ⟨ha.1, fun hl => ha.2 (not_lt.mp hl)⟩

end Collar
end IndexTheory
