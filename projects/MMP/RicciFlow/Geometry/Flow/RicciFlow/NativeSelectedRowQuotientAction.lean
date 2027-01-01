/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorTimeLimit
import RicciFlow.Geometry.Flow.RicciFlow.NativePrescribedQuotientAction
import RicciFlow.Analysis.Sobolev.NativeWeightedVectorSource
import RicciFlow.Geometry.Flow.RicciFlow.NativeDominatedQuotientFamily
import RicciFlow.Geometry.Flow.RicciFlow.NativeOpenUnitQuotientAction

/-! # Sharp quotient action for the actual selected native row evolutions -/
noncomputable section
open DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Geometry.Operator
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Sharp quotient energy and action for the same actual native row evolution used
in the canonical exhaustion limit. Weight bounds are selected before the unit test. -/
def nativeSelectedRowQuotientActionContract
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T) (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S U) hT) : Prop :=
  let q := (S.family.metric c).restrictOpen U
  let g := fun t => (S.family.metric (c - t)).restrictOpen U
  let pt := projIcc 0 T hT.le
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  let rev := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
    (show c - t ∈ Icc (c - T) c from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
  let hb := fun t ht => F.metricBound (c - t) (rev t ht)
  let hA := fun t ht => F.connectionBound (c - t) (rev t ht)
  let κ : Icc (0 : ℝ) T → C^∞⟮I, U; ℝ⟯ := fun t =>
    ⟨fun x : U => k (c - t) (x : M),
      (k (c - t)).contMDiff.comp contMDiff_subtype_val⟩
  let ψ := fun (t : Icc (0 : ℝ) T) (x : U) => (k (c - t) (x : M))⁻¹
  ∃ Ak : ℝ, ∃ hAk : 0 ≤ Ak,
    ∃ hak : ∀ t : Icc (0 : ℝ) T, ∀ x, |κ t x| ≤ Ak,
    ∃ A B : ℝ, ∃ hBndA : 0 ≤ A, ∃ hBndB : 0 ≤ B,
    ∃ hs : ∀ t, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ψ t),
    ∃ ha : ∀ t x, |ψ t x| ≤ A,
    ∃ hgrad : ∀ t x,
      Real.sqrt (q.inner x (gradFun q (ψ t) x) (gradFun q (ψ t) x)) ≤ B,
    let L := fun t => vectorL2Mul q (ψ t) (hs t) A hBndA (ha t)
    let W := fun t => vectorH1Mul q (ψ t) (hs t) A B hBndA hBndB (ha t) (hgrad t)
    let Ft := fun t : Icc (0 : ℝ) T =>
      vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property)
    ∀ (Z : ∀ x : M, TangentSpace I x)
      (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
        (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
      (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M (S.family.metric c),
        (S.family.metric c).inner x (Z x) (Z x) ≤ 1),
    let Mult := (exists_unique_native_source_open_extension (S.family.metric c) U
      Z hZ hunit).choose_spec.1.2.choose
    ∀ b : Lp ℝ 2 (riemannianVolumeMeasure I U q),
      (b =ᵐ[riemannianVolumeMeasure I U q] fun x : U => k c (x : M)) →
    let u : TensorL2 1 0 q := Mult b
    let v : C(Icc (0 : ℝ) T, TensorL2 1 0 q) := F.vectorL2 u
    let Y : timeL2 (TensorH1Compl q 1 0) T := F.vectorH1 u
    let Energy := fun r => vectorL2FamilyMass q g hb (pt r)
      (L (pt r) (v (pt r))) (v (pt r))
    let Diss := fun r =>
      let a := Ft (pt r) (W (pt r) (Y r))
      ⟪tensor11L2Mul (g (pt r)) (κ (pt r)) (κ (pt r)).contMDiff Ak hAk (hak (pt r))
          (tensorCovGradL2Compl (g (pt r)) 1 0 a),
        tensorCovGradL2Compl (g (pt r)) 1 0 a⟫_ℝ
    let Mass := ∫ x : U, k c (x : M) ∂riemannianVolumeMeasure I U q
    v t₀ = u ∧
    AbsolutelyContinuousOnInterval Energy 0 T ∧ ContinuousOn Energy (Icc 0 T) ∧
    Energy 0 = ⟪L t₀ u, u⟫_ℝ ∧ Energy 0 ≤ Mass ∧
    (∀ r, 0 ≤ Diss r) ∧ Integrable Diss (timeMeasure T) ∧
    (∀ t ∈ Icc (0 : ℝ) T,
      0 ≤ Energy t ∧ Energy t ≤ Mass ∧
      Energy t + 2 * ∫ r in (0 : ℝ)..t, Diss r = Energy 0 ∧
      (∫ r in (0 : ℝ)..t, Diss r) ≤ (1 / 2 : ℝ) * Energy 0 ∧
      (∫ r in (0 : ℝ)..t, Diss r) ≤ (1 / 2 : ℝ) * Mass) ∧
    (Integrable (k c) (riemannianVolumeMeasure I M (S.family.metric c)) →
      (∫ x, k c x ∂riemannianVolumeMeasure I M (S.family.metric c)) ≤ 1 →
      ∀ t ∈ Icc (0 : ℝ) T,
        Energy t ≤ 1 ∧ (∫ r in (0 : ℝ)..t, Diss r) ≤ (1 / 2 : ℝ))

open private initial_mass from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDominatedQuotientFamily in
private lemma selected_initial_value
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (F : NativeSlabEvolution (c := c) S hT) (u : TensorL2 1 0 (S.family.metric c)) :
    F.vectorL2 u ⟨0, le_rfl, hT.le⟩ = u := by
  obtain ⟨p, _hm, _hd, hi, _ha, ht⟩ := F.vectorWeak u
  apply sub_eq_zero.mp
  apply (denseRange_vectorH1ToL2 (S.family.metric c)).eq_zero_of_inner_left ℝ
  intro z
  have hz := ht ⟨0, le_rfl, hT.le⟩ z
  rw [initial_mass S.family.metric hT, timeH1.toFun_zero, hi] at hz
  change ⟪F.vectorL2 u ⟨0, le_rfl, hT.le⟩, TensorH1ComplToTensorL2 _ 1 0 z⟫_ℝ =
    ⟪u, TensorH1ComplToTensorL2 _ 1 0 z⟫_ℝ at hz
  rw [inner_sub_left, hz, sub_self]

set_option maxHeartbeats 600000 in
-- Specializing the native source-map uniqueness witnesses unfolds both original carriers.
open private source_energy_bound from RicciFlow.Analysis.Sobolev.NativeWeightedVectorSource in
open private ae_open from RicciFlow.Analysis.Sobolev.NativeSourceOpenExtension in
private lemma selected_source_energy
    (g : SmoothRiemannianMetric I M) (k : C^∞⟮I, M; ℝ⟯)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (hpos : ∀ x : U, 0 < k (x : M))
    (hk : Integrable (fun x : U => k (x : M))
      (riemannianVolumeMeasure I U (g.restrictOpen U)))
    {Ak A : ℝ} (hAk : 0 ≤ Ak) (hA : 0 ≤ A)
    (hak : ∀ x : U, |k (x : M)| ≤ Ak) (ha : ∀ x : U, |(k (x : M))⁻¹| ≤ A)
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M g, g.inner x (Z x) (Z x) ≤ 1)
    (b : Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U)))
    (hb : b =ᵐ[riemannianVolumeMeasure I U (g.restrictOpen U)] fun x : U => k (x : M)) :
    let q := g.restrictOpen U
    let κ : C^∞⟮I, U; ℝ⟯ :=
      ⟨fun x : U => k (x : M), k.contMDiff.comp contMDiff_subtype_val⟩
    let Mult := (exists_unique_native_source_open_extension g U Z hZ hunit).choose_spec.1.2.choose
    let L := vectorL2Mul q (fun x => (κ x)⁻¹)
      (κ.contMDiff.inv₀ (fun x => (hpos x).ne')) A hA ha
    ⟪L (Mult b), Mult b⟫_ℝ ≤ ∫ x : U, k (x : M) ∂riemannianVolumeMeasure I U q := by
  intro q κ Mult L
  have hunitU : ∀ᵐ x ∂riemannianVolumeMeasure I U q,
      q.inner x (Z (x : M)) (Z (x : M)) ≤ 1 := by
    exact ae_open g U _ hunit
  apply source_energy_bound q κ hpos hk Ak A hAk hA hak ha
    (fun x : U => Z (x : M)) hunitU (Mult b)
  intro V
  obtain ⟨hi, he⟩ :=
    (exists_unique_native_source_open_extension g U Z hZ hunit).choose_spec.1.2.choose_spec.1.1.1
      b V
  have hh : (fun x : U => b x * q.inner x (Z (x : M)) (V.val x)) =ᵐ[
      riemannianVolumeMeasure I U q]
      (fun x : U => κ x * q.inner x (Z (x : M)) (V.val x)) := by
    filter_upwards [hb] with x hx
    rw [hx]
    rfl
  exact ⟨hi.congr hh, he.trans (integral_congr_ae hh)⟩


set_option maxHeartbeats 1200000 in
-- Assemble prescribed weighted energy with the actual source and moving weak trace.
open private initial_mass from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDominatedQuotientFamily in
open private row_restrict from
  RicciFlow.Geometry.Flow.RicciFlow.NativeOpenUnitQuotientAction in
/-- Every selected native row evolution obeys the exact source-mass quotient action bound. -/
theorem native_selected_row_quotient_action
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (hU : IsCompact (closure (U : Set M)))
    (F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S U) hT) :
    nativeSelectedRowQuotientActionContract (c := c) S k hT U F := by
  unfold nativeSelectedRowQuotientActionContract
  intro q g pt t₀ rev hb hA κ ψ
  have hreg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : c - t ∈ D.regular :=
    hKD (rev t ht)
  have hR0 : 0 ≤ F.curvatureConstant := zero_le_one.trans F.curvatureConstant_ge_one
  obtain ⟨Ak, hAk, hak, A, B, C₁, D₁, hBndA, hBndB, hC₁, hD₁,
      hs, hd, ha, hgrad, hc, hdg, hw⟩ :=
    native_open_prescribed_quotient_action S hS k hk hpos hheat hU U subset_closure
      hT hR0 hR0 hreg hb hA
      (fun t ht => F.ricciBound (c - t) (rev t ht))
      (fun t ht => F.scalarBound (c - t) (rev t ht))
  refine ⟨Ak, hAk, hak, A, B, hBndA, hBndB, hs, ha, hgrad, ?_⟩
  intro L W Ft Z hZ hunit Mult b hb0 u v Y Energy Diss Mass
  obtain ⟨p₀, hm, hd₀, hi, hva, hvp⟩ := F.vectorWeak u
  obtain ⟨p, _hip, _hp, _hdw, hac, hcont, hE₀, _hRate, _hDeriv, _hFTC,
      hE, hD, hDI, _hRateD, hbal⟩ := hw v Y p₀ hm hd₀ hva hvp
  have hv₀ : v t₀ = u := selected_initial_value (solutionOnRestrictOpen S U) hT F u
  have hcreg : c ∈ D.regular := hKD ⟨sub_le_self c hT.le, le_rfl⟩
  have hkpos : ∀ x : U, 0 < k c (x : M) := fun x => hpos c hcreg x
  let κ₀ : C^∞⟮I, U; ℝ⟯ :=
    ⟨fun x : U => k c (x : M), (k c).contMDiff.comp contMDiff_subtype_val⟩
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (S.family.metric c)
  have hkU : Integrable (fun x : U => k c (x : M))
      (riemannianVolumeMeasure I U q) := by
    have hv : MeasurableEmbedding (Subtype.val : U → M) :=
      U.isOpenEmbedding'.measurableEmbedding
    apply (hv.integrable_map_iff (g := k c)
      (μ := riemannianVolumeMeasure I U q)).mp
    rw [map_riemannianVolumeMeasure_restrictOpen (S.family.metric c) U]
    exact ((k c).contMDiff.continuous.continuousOn.integrableOn_compact hU).mono_set
      subset_closure
  have hak₀ : ∀ x : U, |k c (x : M)| ≤ Ak := by
    intro x
    have hh := hak t₀ x
    change |k (c - 0) (x : M)| ≤ Ak at hh
    simpa only [sub_zero] using hh
  have ha₀ : ∀ x : U, |(k c (x : M))⁻¹| ≤ A := by
    simpa only [ψ, t₀, sub_zero] using ha t₀
  have hL₀ : L t₀ = vectorL2Mul q (fun x => (κ₀ x)⁻¹)
      (κ₀.contMDiff.inv₀ (fun x => (hkpos x).ne')) A hBndA ha₀ := by
    dsimp only [L, ψ, t₀]
    simp only [sub_zero]
    rfl
  have hEu : ⟪L t₀ u, u⟫_ℝ ≤ Mass := by
    rw [hL₀]
    exact selected_source_energy (S.family.metric c) (k c) U hkpos hkU
      hAk hBndA hak₀ ha₀ Z hZ hunit b hb0
  have hinit : Energy 0 = ⟪L t₀ u, u⟫_ℝ := by
    calc
      _ = vectorL2FamilyMass q g hb t₀ (L t₀ (v t₀)) (v t₀) := hE₀
      _ = ⟪L t₀ u, u⟫_ℝ := by
        rw [hv₀, initial_mass (fun r => (S.family.metric r).restrictOpen U) hT hb]
  have hEM : Energy 0 ≤ Mass := hinit.le.trans hEu
  have hbalance : ∀ t ∈ Icc (0 : ℝ) T,
      Energy t + 2 * ∫ r in (0 : ℝ)..t, Diss r = Energy 0 ∧
      (∫ r in (0 : ℝ)..t, Diss r) ≤ (1 / 2 : ℝ) * Energy 0 := by
    intro t ht
    obtain ⟨he, hi'⟩ := hbal t ht
    exact ⟨he.trans hE₀.symm, hi'.trans_eq (congrArg (fun a => (1 / 2 : ℝ) * a) hE₀.symm)⟩
  have hbounds : ∀ t ∈ Icc (0 : ℝ) T,
      0 ≤ Energy t ∧ Energy t ≤ Mass ∧
      Energy t + 2 * ∫ r in (0 : ℝ)..t, Diss r = Energy 0 ∧
      (∫ r in (0 : ℝ)..t, Diss r) ≤ (1 / 2 : ℝ) * Energy 0 ∧
      (∫ r in (0 : ℝ)..t, Diss r) ≤ (1 / 2 : ℝ) * Mass := by
    intro t ht
    obtain ⟨he, hi'⟩ := hbalance t ht
    have hI : 0 ≤ ∫ r in (0 : ℝ)..t, Diss r :=
      intervalIntegral.integral_nonneg_of_forall ht.1 hD
    have hEt : Energy t ≤ Mass := by linarith only [he, hEM, hI]
    exact ⟨hE t ht, hEt, he, hi', hi'.trans (mul_le_mul_of_nonneg_left hEM (by norm_num))⟩
  refine ⟨hv₀, hac, hcont, hinit, hEM, hD, hDI, hbounds, ?_⟩
  intro hkglobal hmass t ht
  have hMass : Mass ≤ 1 :=
    (row_restrict (S.family.metric c) (k c) (fun x => (hpos c hcreg x).le) hkglobal U).2.trans
      hmass
  have hh := hbounds t ht
  exact ⟨hh.2.1.trans hMass, hh.2.2.2.2.trans (by linarith only [hMass])⟩

end DifferentialGeometry.PDE.RicciFlow
end
