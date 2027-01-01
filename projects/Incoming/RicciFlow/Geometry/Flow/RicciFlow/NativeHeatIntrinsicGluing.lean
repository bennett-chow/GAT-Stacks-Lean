/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatSmoothRecovery

/-! # Gluing the reference heat path in intrinsic geometry -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Connection
local notation "Y" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
local notation "P" => ℝ × Y

/-- Glue the chart solutions without changing either the clock or the reference class. -/
def nativeHeatIntrinsicGluingContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (s c : ℝ), s < c → Icc s c ⊆ D.regular →
    let μ := riemannianVolumeMeasure I M (S.family.metric c)
    ∀ (f : M → ℝ) (B : ℝ) (v : ℝ → Lp ℝ 2 μ), Continuous f →
    ContinuousOn v (Icc s c) → (v s : M → ℝ) =ᵐ[μ] f →
    (∀ t ∈ Icc s c, ∀ᵐ x ∂μ, |v t x| ≤ B) →
    (∀ (β : M) (O : Set Y), IsOpen O → IsCompact (closure O) →
        closure O ⊆ Chart.chartTargetEuclid (I := I) β →
        let κ := scalarHeatChartInverse (I := I) β
        let ρ := fun p : P => densityOnEuclid (S.family.metric p.1) β p.2
        let A := fun i j (p : P) => weightedInvGramOnEuclid (S.family.metric p.1) β i j p.2
        ∀ a b : ℝ, s < a → a < b → b < c →
          ∃ w : P → ℝ, ContDiffOn ℝ ∞ w (Ioo a b ×ˢ O) ∧
            (∀ p ∈ Ioo a b ×ˢ O, nativeChartHeatResidual ρ A w p = 0) ∧
            ∀ t ∈ Ioo a b,
              (fun y => v t (κ y)) =ᵐ[volume.restrict O] fun y => w (t, y)) →
    ∃ u, nativeInteriorHeat S s c u ∧ nativeInitialSquare S s f u ∧
      ∀ t ∈ Ioo s c, (∀ x, |u t x| ≤ B) ∧ (u t : M → ℝ) =ᵐ[μ] v t

open private sharp_on_chart from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardChartHeat

private lemma equal_residual {n : ℕ}
    {ρ v w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {A : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (he : v =ᶠ[𝓝 p] w) :
    nativeChartHeatResidual ρ A v p = nativeChartHeatResidual ρ A w p := by
  unfold nativeChartHeatResidual
  rw [he.fderiv_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hf : (fun q => A i j q * fderiv ℝ v q (jetDirection (some i))) =ᶠ[𝓝 p]
      (fun q => A i j q * fderiv ℝ w q (jetDirection (some i))) := by
    filter_upwards [he.eventuallyEq_nhds] with q hq
    rw [hq.fderiv_eq]
  rw [hf.fderiv_eq]

variable {D : RealTimeInterval}

private def chartPath (S : SolutionOn (I := I) (M := M) D) (s c : ℝ)
    (v : ℝ → Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c))) : Prop :=
  ∀ (β : M) (O : Set Y), IsOpen O → IsCompact (closure O) →
    closure O ⊆ Chart.chartTargetEuclid (I := I) β →
    let κ := scalarHeatChartInverse (I := I) β
    let ρ := fun p : P => densityOnEuclid (S.family.metric p.1) β p.2
    let A := fun i j (p : P) => weightedInvGramOnEuclid (S.family.metric p.1) β i j p.2
    ∀ a b : ℝ, s < a → a < b → b < c →
      ∃ w : P → ℝ, ContDiffOn ℝ ∞ w (Ioo a b ×ˢ O) ∧
        (∀ p ∈ Ioo a b ×ˢ O, nativeChartHeatResidual ρ A w p = 0) ∧
        ∀ t ∈ Ioo a b,
          (fun y => v t (κ y)) =ᵐ[volume.restrict O] fun y => w (t, y)

omit [I.Boundaryless] in
private lemma elapsed_charts (S : SolutionOn (I := I) (M := M) D)
    {s c : ℝ} (h : s < c) {v : ℝ → Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c))}
    (hc : chartPath S s c v) :
    nativeForwardChartSmooth S (sub_pos.mpr h) (c := c) (fun r => v (s + r)) := by
  unfold nativeForwardChartSmooth
  intro pt μ β W O _ hWc hWs ho hOW a b ha hab hb
  have hco := hWc.of_isClosed_subset isClosed_closure (hOW.trans subset_closure)
  have hs := hOW.trans (subset_closure.trans hWs)
  obtain ⟨w, hw, _, he⟩ := hc β O ho hco hs (s + a) (s + b) (by linarith)
    (by linarith) (by linarith)
  let g := fun p : P => (s + p.1, p.2)
  have hg : ContDiff ℝ ∞ g := (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  have hi : MapsTo g (Ioo a b ×ˢ O) (Ioo (s + a) (s + b) ×ˢ O) :=
    fun _ hp => ⟨⟨by dsimp [g]; linarith [hp.1.1], by dsimp [g]; linarith [hp.1.2]⟩, hp.2⟩
  have hwg := hw.comp hg.contDiffOn hi
  refine ⟨w ∘ g, hwg, ?_⟩
  intro r hr
  have ht : r ∈ Icc 0 (c - s) := ⟨(ha.trans hr.1).le, (hr.2.trans hb).le⟩
  have heq := he (s + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
  simp only [pt, projIcc_of_mem (sub_pos.mpr h).le ht]
  refine ⟨heq, ?_⟩
  intro B hB
  apply sharp_on_chart ho (v := fun y => (w ∘ g) (r, y))
    (hwg.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => ⟨hr, hy⟩))
  filter_upwards [heq, ae_chartInverse_of_ae (S.family.metric c) β ho.measurableSet hco hs hB]
    with y hy hy'
  change |w (s + r, y)| ≤ B
  rw [← hy]
  exact hy'

private lemma original_equation (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {s c : ℝ} (hr : Icc s c ⊆ D.regular)
    {v : ℝ → Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c))}
    (hc : chartPath S s c v) {f : ℝ → M → ℝ}
    (hf : ∀ t ∈ Ioo s c, ContMDiff I 𝓘(ℝ) ∞ (f t))
    (he : ∀ t ∈ Ioo s c, f t =ᵐ[riemannianVolumeMeasure I M (S.family.metric c)] v t)
    (t : ℝ) (ht : t ∈ Ioo s c) (x : M) :
    HasDerivAt (fun r => f r x)
      (laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (f t) x) t := by
  let y := toEuclidean (extChartAt I x x)
  let κ := scalarHeatChartInverse (I := I) x
  have hy : y ∈ Chart.chartTargetEuclid (I := I) x :=
    ⟨_, (extChartAt I x).map_source (mem_extChartAt_source x), rfl⟩
  have hx : κ y = x := by
    simp only [κ, y, scalarHeatChartInverse, ContinuousLinearEquiv.symm_apply_apply,
      (extChartAt I x).left_inv (mem_extChartAt_source x)]
  obtain ⟨O, ho, hyo, hs, hco⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton : IsCompact {y}) (chartTargetEuclid_isOpen (I := I) x)
    (singleton_subset_iff.mpr hy)
  obtain ⟨a, ha, hat⟩ := exists_between ht.1
  obtain ⟨b, htb, hb⟩ := exists_between ht.2
  obtain ⟨w, hw, hp, hwv⟩ := hc x O ho hco hs a b ha (hat.trans htb) hb
  have hi : Ioo a b ⊆ Ioo s c := Ioo_subset_Ioo ha.le hb.le
  have hk : ContinuousOn κ O :=
    (contMDiffOn_chart_symm (I := I) x).continuousOn.mono (subset_closure.trans hs)
  let u := fun p : P => f p.1 (κ p.2)
  have heq : EqOn u w (Ioo a b ×ˢ O) := by
    rintro ⟨r, z⟩ ⟨hrt, hz⟩
    have he' : (fun q => f r (κ q)) =ᵐ[volume.restrict O] fun q => w (r, q) :=
      EventuallyEq.trans (ae_chartInverse_of_ae (S.family.metric c) x ho.measurableSet
        hco hs (he r (hi hrt))) (hwv r hrt)
    exact Measure.eqOn_open_of_ae_eq he' ho ((hf r (hi hrt)).continuous.comp_continuousOn hk)
      (hw.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hq => ⟨hrt, hq⟩)) hz
  have hmem : (t, y) ∈ Ioo a b ×ˢ O := ⟨⟨hat, htb⟩, hyo (mem_singleton _)⟩
  have hnear : u =ᶠ[𝓝 (t, y)] w :=
    ((isOpen_Ioo.prod ho).eventually_mem hmem).mono fun _ h => heq h
  have hreg := hi.trans (Ioo_subset_Icc_self.trans hr)
  have hd := (native_heat_chart_field S hS _ x O univ isOpen_Ioo hreg ho
    (subset_closure.trans hs) isOpen_univ (mapsTo_univ _ _) f
    (fun r h => (hf r (hi h)).contMDiffOn) (hw.congr heq) t hmem.1 y hmem.2).mp
      ((equal_residual hnear).trans (hp _ hmem))
  change HasDerivAt (fun r => f r (κ y))
    (laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (f t) (κ y)) t at hd
  rwa [hx] at hd

/-- The elapsed-time gluing and the physical clock represent exactly the same path. -/
theorem native_heat_intrinsic_gluing (S : SolutionOn (I := I) (M := M) D) :
    nativeHeatIntrinsicGluingContract S := by
  intro hS s c h hr μ f B v hf hv h0 hb hc
  have hT := sub_pos.mpr h
  let pt := projIcc 0 (c - s) hT.le
  let u := fun r : Icc (0 : ℝ) (c - s) => v (s + r)
  have hi (r : ℝ) (hr : r ∈ Icc 0 (c - s)) : s + r ∈ Icc s c :=
    ⟨le_add_of_nonneg_right hr.1, by linarith [hr.2]⟩
  have hu : Continuous u := hv.comp_continuous (continuous_const.add continuous_subtype_val)
    (fun r => hi r r.property)
  obtain ⟨w, hw, he⟩ := native_forward_gluing S c (c - s) hT u
    (elapsed_charts S h (v := v) hc)
  have hur (r : ℝ) (hr : r ∈ Icc 0 (c - s)) : u (pt r) = v (s + r) := by
    simp only [u, pt, projIcc_of_mem hT.le hr]
  let W := fun t => w (t - s)
  have ht (t) (ht : t ∈ Ioo s c) : t - s ∈ Ioo 0 (c - s) :=
    ⟨sub_pos.mpr ht.1, sub_lt_sub_right ht.2 _⟩
  have hW (t) (h' : t ∈ Ioo s c) : W t =ᵐ[μ] v t := by
    have heq := (he _ (ht _ h')).2.1
    rw [hur _ (Ioo_subset_Icc_self (ht _ h')), add_sub_cancel] at heq
    exact heq
  have hwB (r) (hr : r ∈ Ioo 0 (c - s)) : ∀ x, |w r x| ≤ B := by
    apply (he _ hr).2.2.2.2 B
    rw [hur _ (Ioo_subset_Icc_self hr)]
    exact hb _ (hi _ (Ioo_subset_Icc_self hr))
  have hpath : nativeHeatComparisonPath S c (c - s) B w := by
    refine ⟨hw, fun r h' => ⟨(he r h').1, fun x => ⟨hwB r h' x, ?_⟩⟩⟩
    have hrt : s + r ∈ Ioo s c := ⟨by linarith [h'.1], by linarith [h'.2]⟩
    have hd := original_equation S hS hr (v := v) hc (f := W)
      (fun t htt => (he _ (ht t htt)).1) hW (s + r) hrt x
    have hshift := hd.scomp r ((hasDerivAt_id' r).const_add s)
    simp only [Function.comp_def, one_smul, W, add_sub_cancel_left] at hshift
    simpa only [sub_sub_cancel] using hshift
  have hz : (u ⟨0, le_rfl, hT.le⟩ : M → ℝ) =ᵐ[μ] f := by simpa only [u, add_zero] using h0
  obtain ⟨z, hzt, hsq, hzW⟩ :=
    native_elapsed_heat_trace S hS s c h hr f B w u hf hpath hu hz (fun r h => (he r h).2.1)
  refine ⟨z, hzt, hsq, ?_⟩
  intro t htt
  have heq : (z t : M → ℝ) = W t := funext (hzW t htt)
  rw [heq]
  exact ⟨hwB _ (ht _ htt), hW _ htt⟩

end DifferentialGeometry.PDE.RicciFlow
end
