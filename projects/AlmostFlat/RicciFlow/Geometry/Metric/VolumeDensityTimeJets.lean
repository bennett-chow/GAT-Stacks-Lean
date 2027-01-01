/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.SmoothFiniteProductJetContinuity
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityFamily
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Joint time jets of actual Riemannian volume densities

A merely topological parameter family is controlled through actual time jets
of its chart Gram entries. Fixed-chart determinant, square-root and quotient
formulas produce the joint time jets of the geometric volume density. No
assumption about spatial metric topology replaces these time-jet inputs.
-/

noncomputable section
open Set Bundle Filter Topology
open scoped Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Tensor.Coordinates

namespace DifferentialGeometry.Integral.Measure

private theorem scalar_to_withinJets {P : Type*} [TopologicalSpace P]
    {U : Set ℝ} (hU : IsOpen U) {f : P → ℝ → ℝ} (n : ℕ)
    (hj : Continuous (fun q : P × U => iteratedDeriv n (f q.1) q.2)) :
    Continuous (fun q : P × U => iteratedFDerivWithin ℝ n (f q.1) U q.2) := by
  have hc := (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin n) ℝ).continuous.comp hj
  apply hc.congr
  intro q
  dsimp only [Function.comp_apply]
  rw [iteratedFDerivWithin_of_isOpen n hU q.2.property, iteratedFDeriv_eq_equiv_comp]
  rfl

private theorem within_to_scalarJets {P : Type*} [TopologicalSpace P]
    {U : Set ℝ} (hU : IsOpen U) {f : P → ℝ → ℝ} (n : ℕ)
    (hj : Continuous (fun q : P × U => iteratedFDerivWithin ℝ n (f q.1) U q.2)) :
    Continuous (fun q : P × U => iteratedDeriv n (f q.1) q.2) := by
  have hc := (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin n) ℝ).symm.continuous.comp hj
  apply hc.congr
  intro q
  dsimp only [Function.comp_apply]
  rw [iteratedFDerivWithin_of_isOpen n hU q.2.property, iteratedDeriv_eq_equiv_comp]
  rfl

variable {P E H M : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem chartDensity_timeJets (N : ℕ∞) {U : Set ℝ} (hU : IsOpen U)
    {g : P → ℝ → SmoothRiemannianMetric I M} (α : M)
    (hs : ∀ p x, x ∈ (trivializationAt E (TangentSpace I) α).baseSet →
      ∀ i j : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ N (fun t => chartGramMatrix (g p t) α x i j) U)
    (hj : ∀ i j : Fin (Module.finrank ℝ E), ∀ n : ℕ, (n : ℕ∞) ≤ N →
      ContinuousOn (fun z : (P × ℝ) × M =>
        iteratedDeriv n (fun t => chartGramMatrix (g z.1.1 t) α z.2 i j) z.1.2)
        ((univ ×ˢ U) ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (n : ℕ) (hn : (n : ℕ∞) ≤ N) :
    Continuous (fun z : (P × (trivializationAt E (TangentSpace I) α).baseSet) × U =>
      iteratedDeriv n (fun t => chartDensity (g z.1.1 t) α z.1.2) z.2) := by
  classical
  let B := (trivializationAt E (TangentSpace I) α).baseSet
  let f (i j : Fin (Module.finrank ℝ E)) (p : P × B) (t : ℝ) :=
    chartGramMatrix (g p.1 t) α p.2 i j
  have hfs (i j : Fin (Module.finrank ℝ E)) (p : P × B) :
      ContDiffOn ℝ N (f i j p) U := hs p.1 p.2 p.2.property i j
  have hfj (i j : Fin (Module.finrank ℝ E)) (k : ℕ) (hk : (k : ℕ∞) ≤ N) :
      Continuous (fun z : (P × B) × U => iteratedFDerivWithin ℝ k (f i j z.1) U z.2) := by
    apply scalar_to_withinJets hU k
    exact (hj i j k hk).comp_continuous
      (show Continuous (fun z : (P × B) × U => ((z.1.1, (z.2 : ℝ)), (z.1.2 : M)))
        by fun_prop)
      (fun z => ⟨⟨mem_univ _, z.2.property⟩, z.1.2.property⟩)
  have hprod (σ : Equiv.Perm (Fin (Module.finrank ℝ E))) (k : ℕ) (hk : (k : ℕ∞) ≤ N) :=
    continuous_iteratedFDerivWithin_finsetProd_of_le N hU Finset.univ
      (fun i _ p => hfs (σ i) i p) (fun i _ j hjN => hfj (σ i) i j hjN) k hk
  have hsign (a : ℝ) (k : ℕ) (hk : (k : ℕ∞) ≤ N) : Continuous (fun z : (P × B) × U =>
      iteratedFDerivWithin ℝ k (fun _ : ℝ => a) U z.2) :=
    (continuousOn_iff_continuous_domRestrict.mp
      ((contDiffOn_const : ContDiffOn ℝ N (fun _ : ℝ => a) U).continuousOn_iteratedFDerivWithin
        (by exact_mod_cast hk) hU.uniqueDiffOn)).comp continuous_snd
  have hterm (σ : Equiv.Perm (Fin (Module.finrank ℝ E))) (k : ℕ) (hk : (k : ℕ∞) ≤ N) :=
    continuous_iteratedFDerivWithin_mul_of_le N hU
      (fun _ : P × B => (contDiffOn_const : ContDiffOn ℝ N
        (fun _ : ℝ => (σ.sign : ℝ)) U))
      (fun p => contDiffOn_prod (t := Finset.univ) (fun i _ => hfs (σ i) i p))
      (hsign (σ.sign : ℝ)) (hprod σ) k hk
  have hdet (k : ℕ) (hk : (k : ℕ∞) ≤ N) : Continuous (fun z : (P × B) × U =>
      iteratedFDerivWithin ℝ k
        (fun t => (chartGramMatrix (g z.1.1 t) α z.1.2).det) U z.2) := by
    have hc := continuous_iteratedFDerivWithin_finsetSum_of_le N hU Finset.univ
      (fun σ _ p => (contDiffOn_const : ContDiffOn ℝ N
        (fun _ : ℝ => (Equiv.Perm.sign σ : ℝ)) U).mul
          (contDiffOn_prod (t := Finset.univ) (fun i _ => hfs (σ i) i p)))
      (fun σ _ j hjN => hterm σ j hjN) k hk
    convert hc using 1
    simp only [Matrix.det_apply, Units.smul_def, f, zsmul_eq_mul]
  have hds (p : P × B) : ContDiffOn ℝ N
      (fun t => (chartGramMatrix (g p.1 t) α p.2).det) U := by
    have hc := ContDiffOn.sum (s := Finset.univ)
      (fun σ _ => (contDiffOn_const : ContDiffOn ℝ N
        (fun _ : ℝ => (Equiv.Perm.sign σ : ℝ)) U).mul
          (contDiffOn_prod (t := Finset.univ) (fun i _ => hfs (σ i) i p)))
    convert hc using 1
    simp only [Matrix.det_apply, Units.smul_def, f, zsmul_eq_mul]
  apply within_to_scalarJets hU (f := fun p : P × B =>
    fun t => chartDensity (g p.1 t) α p.2) n
  exact continuous_iteratedFDerivWithin_comp_left_of_le N hU isOpen_Ioi
    (contDiffOn_id.sqrt (fun _ hx => ne_of_gt hx)) hds
    (fun p _ _ => chartGramMatrix_det_pos _ α p.2.property) hdet n hn

variable [T2Space M] [SigmaCompactSpace M]

/-- Original chart Gram time regularity gives the same time regularity of the
literal fixed-reference density. No derivative of one higher order is used. -/
theorem contDiffOn_riemannianVolumeDensity_of_chartGramTimeRegularity (N : ℕ∞)
    (q : SmoothRiemannianMetric I M) {U : Set ℝ}
    {g : ℝ → SmoothRiemannianMetric I M}
    (hs : ∀ α x, x ∈ (trivializationAt E (TangentSpace I) α).baseSet →
      ∀ i j : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ N (fun t => chartGramMatrix (g t) α x i j) U) (x : M) :
    ContDiffOn ℝ N (fun t => riemannianVolumeDensity q (g t) x) U := by
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) x
  classical
  have hdet : ContDiffOn ℝ N (fun t => (chartGramMatrix (g t) x x).det) U := by
    have hc := ContDiffOn.sum (s := Finset.univ)
      (fun σ _ => (contDiffOn_const : ContDiffOn ℝ N
        (fun _ : ℝ => (Equiv.Perm.sign σ : ℝ)) U).mul
          (contDiffOn_prod (t := Finset.univ) (fun i _ => hs x x hx (σ i) i)))
    convert hc using 1
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  have hnum : ContDiffOn ℝ N (fun t => chartDensity (g t) x x) U :=
    hdet.sqrt (fun t _ => ne_of_gt (chartGramMatrix_det_pos (g t) x hx))
  apply (hnum.div_const (chartDensity q x x)).congr
  intro t _
  exact riemannianVolumeDensity_apply_of_mem_chart_source q (g t) x hx

/-- Joint time jets of actual chart Gram entries produce joint time jets through order `N` of
fixed-reference volume density. The time slices of the original entries are
of class `C^N`. No derivatives in the parameter or extra regularity of the derived
density is assumed. The manifold may have corners. -/
theorem continuousOn_iteratedDeriv_riemannianVolumeDensity_of_chartGramTimeJets_of_le
    (N : ℕ∞)
    (q : SmoothRiemannianMetric I M) {U : Set ℝ} (hU : IsOpen U)
    {g : P → ℝ → SmoothRiemannianMetric I M}
    (hs : ∀ p α x, x ∈ (trivializationAt E (TangentSpace I) α).baseSet →
      ∀ i j : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ N (fun t => chartGramMatrix (g p t) α x i j) U)
    (hj : ∀ α, ∀ i j : Fin (Module.finrank ℝ E), ∀ n : ℕ, (n : ℕ∞) ≤ N →
      ContinuousOn (fun z : (P × ℝ) × M =>
        iteratedDeriv n (fun t => chartGramMatrix (g z.1.1 t) α z.2 i j) z.1.2)
        ((univ ×ˢ U) ×ˢ (trivializationAt E (TangentSpace I) α).baseSet))
    (n : ℕ) (hn : (n : ℕ∞) ≤ N) :
    ContinuousOn (fun z : (P × ℝ) × M =>
      iteratedDeriv n (fun t => riemannianVolumeDensity q (g z.1.1 t) z.2) z.1.2)
      ((univ ×ˢ U) ×ˢ univ) := by
  have hlocal (α : M) : ContinuousOn (fun z : (P × ℝ) × M =>
      iteratedDeriv n (fun t => riemannianVolumeDensity q (g z.1.1 t) z.2) z.1.2)
      ((univ ×ˢ U) ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
    let B := (trivializationAt E (TangentSpace I) α).baseSet
    have hn := chartDensity_timeJets N hU α (fun p => hs p α) (hj α) n hn
    have hd : Continuous (fun z : (P × B) × U => chartDensity q α z.1.2) :=
      (chartDensity_contMDiffOn q α).continuousOn.comp_continuous
        (by fun_prop) (fun z => z.1.2.property)
    have hc := hn.div hd (fun z => ne_of_gt (chartDensity_pos q α z.1.2.property))
    rw [continuousOn_iff_continuous_domRestrict]
    have hc' := hc.comp
      (show Continuous (fun z : ((univ ×ˢ U) ×ˢ B) =>
        ((z.val.1.1, (⟨z.val.2, z.property.2⟩ : B)),
          (⟨z.val.1.2, z.property.1.2⟩ : U))) by fun_prop)
    apply hc'.congr
    intro z
    have he : (fun t => riemannianVolumeDensity q (g z.val.1.1 t) z.val.2) =
        (fun t => chartDensity (g z.val.1.1 t) α z.val.2 / chartDensity q α z.val.2) := by
      funext t
      exact riemannianVolumeDensity_apply_of_mem_chart_source q _ α z.property.2
    change iteratedDeriv n (fun t => chartDensity (g z.val.1.1 t) α z.val.2)
      z.val.1.2 / chartDensity q α z.val.2 =
      iteratedDeriv n (fun t => riemannianVolumeDensity q (g z.val.1.1 t) z.val.2)
        z.val.1.2
    rw [he, iteratedDeriv_div_const]
  intro z hz
  have hx : z.2 ∈ (trivializationAt E (TangentSpace I) z.2).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) z.2
  exact ((hlocal z.2).continuousAt
    (((isOpen_univ.prod hU).prod
      (trivializationAt E (TangentSpace I) z.2).open_baseSet).mem_nhds
        ⟨hz.1, hx⟩)).continuousWithinAt

/-- Joint time jets of actual chart Gram entries produce all joint time jets of
fixed-reference volume density. The time slices of the original entries are
smooth. No derivatives in the parameter or extra regularity of the derived
density is assumed. The manifold may have corners. -/
theorem continuousOn_iteratedDeriv_riemannianVolumeDensity_of_chartGramTimeJets
    (q : SmoothRiemannianMetric I M) {U : Set ℝ} (hU : IsOpen U)
    {g : P → ℝ → SmoothRiemannianMetric I M}
    (hs : ∀ p α x, x ∈ (trivializationAt E (TangentSpace I) α).baseSet →
      ∀ i j : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞ (fun t => chartGramMatrix (g p t) α x i j) U)
    (hj : ∀ α, ∀ i j : Fin (Module.finrank ℝ E), ∀ n,
      ContinuousOn (fun z : (P × ℝ) × M =>
        iteratedDeriv n (fun t => chartGramMatrix (g z.1.1 t) α z.2 i j) z.1.2)
        ((univ ×ˢ U) ×ˢ (trivializationAt E (TangentSpace I) α).baseSet)) (n : ℕ) :
    ContinuousOn (fun z : (P × ℝ) × M =>
      iteratedDeriv n (fun t => riemannianVolumeDensity q (g z.1.1 t) z.2) z.1.2)
      ((univ ×ˢ U) ×ˢ univ) := by
  exact continuousOn_iteratedDeriv_riemannianVolumeDensity_of_chartGramTimeJets_of_le
    ⊤ q hU hs (fun α i j k _ => hj α i j k) n le_top

end DifferentialGeometry.Integral.Measure
