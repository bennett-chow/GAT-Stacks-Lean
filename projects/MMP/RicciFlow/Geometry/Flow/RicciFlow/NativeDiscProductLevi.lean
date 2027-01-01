/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialReferenceVolumeRicci
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscScaleAction

/-! # Curvature of a product in the regular chart -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open DifferentialGeometry.DifferentialForm
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- Levi form of the actual negative divisor log on its regular locus.
No chart extension of the potential and no second derivative of
the chart are assumed. -/
def nativeDiscProductLeviContract (L : Sc) : Prop :=
  ∀ (n : ℕ) (Ω : TopologicalSpace.Opens (Model (n + 2)))
    (s : Finset (Fin (n + 2))) (q : Model (n + 2) → ℝ) (ψ : Model (n + 2) → M),
    ContDiffOn ℝ ∞ q Ω → (∀ x ∈ (Ω : Set (Model (n + 2))), 0 < q x) →
    (∀ x ∈ (Ω : Set (Model (n + 2))), (∀ i ∈ s, coord n i x ≠ 0) →
      MDifferentiableAt 𝓘(ℂ, Model (n + 2)) 𝓘(ℂ, E) ψ x ∧
      L (ψ x) = 1 - Real.log (q x * ∏ i ∈ s, ‖coord n i x‖ ^ 2)) →
    ∀ x ∈ (Ω : Set (Model (n + 2))), (∀ i ∈ s, coord n i x ≠ 0) →
      let e := mfderiv 𝓘(ℝ, Model (n + 2)) II ψ x
      ∀ v w : Model (n + 2),
        manifoldDdc J (-L) (-L).contMDiff (ψ x) ![e v, e w] =
          ddC (fun z => Real.log (q z) - 1) x ![v, w]

open FCapacityPotentialRicciFlowProof FCapacityReferenceVolumeRicciProof
open private real_fderiv_complexJ from RicciFlow.Analysis.Complex.SmoothLogNormCurvature

private lemma smooth_on_line {n : ℕ} {U : Set (Model 1)} (ho : IsOpen U)
    {F : Model 1 → Model n} (hF : ∀ z ∈ U, DifferentiableAt ℂ F z) :
    ContDiffOn ℂ ∞ F U := by
  let p : ℂ ≃L[ℂ] Model 1 := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hd : DifferentiableOn ℂ (F ∘ p) (p ⁻¹' U) :=
    fun z hz => ((hF _ hz).comp z p.differentiableAt).differentiableWithinAt
  have hs : ContDiffOn ℂ ∞ (F ∘ p) (p ⁻¹' U) := hd.contDiffOn (ho.preimage p.continuous)
  have hmap : MapsTo p.symm U (p ⁻¹' U) := by
    intro z hz
    simpa using hz
  simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using
    hs.comp p.symm.contDiff.contDiffOn hmap

private lemma pair_comp {m n : ℕ} (α : RealForm n 2) (a : Model m →L[ℝ] Model n)
    (v w : Model m) : α.compContinuousLinearMap a ![v, w] = α ![a v, a w] := by
  rw [compContinuousLinearMap_apply]
  congr 1
  ext i
  fin_cases i <;> rfl

private lemma line_pullback {m n : ℕ} {U : Set (Model m)} {V : Set (Model n)}
    {F : Model m → Model n} {u : Model m → ℝ} {f : Model n → ℝ}
    (ho : IsOpen U) (hv : IsOpen V) (hF : ∀ y ∈ U, DifferentiableAt ℂ F y)
    (hm : MapsTo F U V) (hu : ContDiffOn ℝ ∞ u U) (hf : ContDiffOn ℝ ∞ f V)
    (he : EqOn u (f ∘ F) U) {x : Model m} (hx : x ∈ U) (v : Model m) :
    let e := fderiv ℝ F x
    ddC u x ![v, complexJ m v] = ddC f (F x) ![e v, e (complexJ m v)] := by
  intro e
  let p : ℂ ≃L[ℂ] Model 1 := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let a : Model 1 →L[ℂ] Model m := p.symm.toContinuousLinearMap.smulRight v
  let l := fun z => x + a z
  let W := l ⁻¹' U
  have hl : ContDiff ℂ ∞ l := contDiff_const.add a.contDiff
  have hw : IsOpen W := ho.preimage hl.continuous
  have hl0 : l 0 = x := by simp [l]
  have h0 : (0 : Model 1) ∈ W := by
    change l 0 ∈ U
    rwa [hl0]
  have hG : ContDiffOn ℂ ∞ (F ∘ l) W :=
    smooth_on_line hw fun z hz => (hF _ hz).comp z (hl.differentiable (by simp) z)
  have hEq : u ∘ l =ᶠ[𝓝 0] f ∘ (F ∘ l) := by
    filter_upwards [hw.mem_nhds h0] with z hz
    exact he hz
  have ht := ddC_congr hEq
  have hmap : MapsTo l W U := fun _ hz => hz
  rw [ddC_pullback hw ho hl.contDiffOn hmap hu h0,
    ddC_pullback hw hv hG (hm.comp hmap) hf h0,
    fderiv_comp (𝕜 := ℝ) 0 ((hF _ h0).restrictScalars ℝ)
      ((hl.differentiable (by simp) 0).restrictScalars ℝ),
    Function.comp_apply, hl0] at ht
  have ht' := DFunLike.congr_fun ht ![p 1, complexJ 1 (p 1)]
  have ha : fderiv ℝ l 0 (p 1) = v := by
    have hd := (a.restrictScalars ℝ).hasFDerivAt (x := 0)
    have h : HasFDerivAt l (a.restrictScalars ℝ) 0 := hd.const_add x
    rw [h.fderiv]
    change p.symm (p 1) • v = v
    simp
  rw [pair_comp, pair_comp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    real_fderiv_complexJ (hl.differentiable (by simp) 0), ha] at ht'
  exact ht'

private lemma polar_pullback {m n : ℕ} {U : Set (Model m)} {V : Set (Model n)}
    {F : Model m → Model n} {u : Model m → ℝ} {f : Model n → ℝ}
    (ho : IsOpen U) (hv : IsOpen V) (hF : ∀ y ∈ U, DifferentiableAt ℂ F y)
    (hm : MapsTo F U V) (hu : ContDiffOn ℝ ∞ u U) (hf : ContDiffOn ℝ ∞ f V)
    (he : EqOn u (f ∘ F) U) {x : Model m} (hx : x ∈ U) :
    ddC u x = (ddC f (F x)).compContinuousLinearMap (fderiv ℝ F x) := by
  apply sub_eq_zero.mp
  apply form_eq_zero_of_complex_diagonal
  · intro v w
    rw [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.sub_apply, pair_comp,
      pair_comp, real_fderiv_complexJ (hF x hx), real_fderiv_complexJ (hF x hx),
      ddC_complexJ (hu.contDiffAt (ho.mem_nhds hx)),
      ddC_complexJ (hf.contDiffAt (hv.mem_nhds (hm hx)))]
  · intro v
    rw [ContinuousAlternatingMap.sub_apply, pair_comp]
    exact sub_eq_zero.mpr (line_pullback ho hv hF hm hu hf he hx v)

private lemma complex_chart_pull {m : ℕ} (ψ : Model m → M)
    {U : Set (Model m)} (ho : IsOpen U)
    (hψ : ∀ y ∈ U, MDifferentiableAt 𝓘(ℂ, Model m) 𝓘(ℂ, E) ψ y)
    (L : Sc) (u : Model m → ℝ) (hu : ContDiffOn ℝ ∞ u U)
    (he : EqOn u (⇑L ∘ ψ) U) {x : Model m} (hx : x ∈ U) (v w : Model m) :
    let e := mfderiv 𝓘(ℝ, Model m) II ψ x
    manifoldDdc J L L.contMDiff (ψ x) ![e v, e w] = ddC u x ![v, w] := by
  intro e
  let a := modelIso E
  let c := linearChart a (ψ x)
  have hc := isStandardChartFor_linearChart a (ψ x)
  have hx' : ψ x ∈ c.source := mem_linearChart_source _ _
  let W := U ∩ ψ ⁻¹' c.source
  have hw : IsOpen W :=
    (show ContinuousOn ψ U from fun y hy =>
      (hψ y hy).continuousAt.continuousWithinAt).isOpen_inter_preimage ho c.open_source
  have hW : x ∈ W := ⟨hx, hx'⟩
  have hm : MapsTo (c ∘ ψ) W c.target := fun y hy => c.map_source hy.2
  have hd (y) (hy : y ∈ W) : DifferentiableAt ℂ (c ∘ ψ) y := by
    apply mdifferentiableAt_iff_differentiableAt.mp
    have hym : ψ y ∈ (chartAt E (ψ x)).source := by
      rw [← linearChart_source a]
      exact hy.2
    have ht := (contMDiffOn_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) (ψ x))).contMDiffAt
      ((chartAt E (ψ x)).open_source.mem_nhds hym)
    have ha : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Model (Module.finrank ℂ E)) ∞ a := a.contDiff.contMDiff
    exact (ha.mdifferentiableAt (by simp)).comp y
      ((ht.mdifferentiableAt (by simp)).comp y (hψ y hy.1))
  have heq : EqOn u ((⇑L ∘ c.symm) ∘ (c ∘ ψ)) W := by
    intro y hy
    simp only [Function.comp_apply, c.left_inv hy.2]
    exact he hy.1
  have hb := polar_pullback hw c.open_target hd hm (hu.mono inter_subset_left)
    (hc.contDiffOn_comp_symm L.contMDiff) heq hW
  have hj := (hc.1.contMDiffAt (c.open_source.mem_nhds hx')).mdifferentiableAt (by simp)
  have hd' := mfderiv_comp x hj (ComplexManifold.mdifferentiableAt_real_of_complex (hψ x hx))
  rw [mfderiv_eq_fderiv] at hd'
  change fderiv ℝ (c ∘ ψ) x =
    (show Model m →L[ℝ] Model (Module.finrank ℂ E) from
      (mfderiv II 𝓘(ℝ, Model (Module.finrank ℂ E)) c (ψ x)).comp e) at hd'
  rw [manifoldDdc_apply_of_isStandardChartFor J hc L.contMDiff hx', hb, pair_comp, hd']
  rfl

open private contDiffOn_log_normSq from RicciFlow.Analysis.Complex.SmoothLogNormCurvature

/-- On the regular set, the coordinate product contributes a
pluriharmonic term. No bound on its first derivative is used. -/
theorem native_disc_product_levi (L : Sc) : nativeDiscProductLeviContract L := by
  intro n Ω s q ψ hq hp hψ x hx hs e v w
  let U : Set (Model (n + 2)) := regularSet n Ω s
  have ho : IsOpen U := (regularSet n Ω s).isOpen
  have hi : U ⊆ (Ω : Set (Model (n + 2))) :=
    fun y hy => ((mem_regularSet_iff Ω s y).mp hy).1
  have hxU : x ∈ U := (mem_regularSet_iff Ω s x).mpr ⟨hx, hs⟩
  let a := definingFunction n s
  have ha : ContDiffOn ℂ ∞ a U := (contDiff_prod fun i _ => (coord n i).contDiff).contDiffOn
  have hn (y) (hy : y ∈ U) : a y ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr ((mem_regularSet_iff Ω s y).mp hy).2
  let u := fun z => Real.log (q z) - 1
  have hu : ContDiffOn ℝ ∞ u U :=
    ((hq.log (fun y hy => (hp y hy).ne')).sub contDiffOn_const).mono hi
  let f := fun z => u z + Real.log (Complex.normSq (a z))
  have hf : ContDiffOn ℝ ∞ f U := hu.add (contDiffOn_log_normSq ha hn)
  have he : EqOn f (⇑(-L) ∘ ψ) U := by
    intro y hy
    have hr := (hψ y (hi hy) ((mem_regularSet_iff Ω s y).mp hy).2).2
    have hprod : Complex.normSq (a y) = ∏ i ∈ s, ‖coord n i y‖ ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, show a y = ∏ i ∈ s, coord n i y from rfl,
        norm_prod, Finset.prod_pow]
    change Real.log (q y) - 1 + Real.log (Complex.normSq (a y)) = -L (ψ y)
    rw [hr, ← hprod, Real.log_mul (hp y (hi hy)).ne' (Complex.normSq_pos.mpr (hn y hy)).ne']
    ring
  have hd (y) (hy : y ∈ U) := (hψ y (hi hy) ((mem_regularSet_iff Ω s y).mp hy).2).1
  exact (complex_chart_pull ψ ho hd (-L) f hf he hxU v w).trans
    (DFunLike.congr_fun (ddC_frame_weight ho ha hn hu hxU) ![v, w])

end DifferentialGeometry.PDE.RicciFlow
end
