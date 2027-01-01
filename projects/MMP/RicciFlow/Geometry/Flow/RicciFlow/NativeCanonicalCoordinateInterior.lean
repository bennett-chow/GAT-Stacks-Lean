/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalScalarSpacetime
import RicciFlow.Geometry.Flow.RicciFlow.NativeReversedScalarInteriorRegularity
import RicciFlow.Analysis.Sobolev.NativeCompactCoordinateCoframe

/-! # Actual canonical coordinate interior estimates -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped NNReal Manifold ContDiff Topology InnerProductSpace ENNReal BigOperators
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Original coordinate contractions gain interior derivatives uniformly in unit tests. -/
def nativeCanonicalCoordinateInteriorContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT) : Prop :=
  let q := S.family.metric c
  let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
  let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  let hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT := ht.choose.choose
  let pt := projIcc 0 T hT.le
  let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
    sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
  ∀ V : O,
    let qV := q.restrictOpen V.val
    let g := fun r => (S.family.metric r).restrictOpen V.val
    ∀ (α : V.val) (Ω : Set Eucl) (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
      (hΩs : closure Ω ⊆ Chart.chartTargetEuclid (I := I) α),
    ∀ (a b : ℝ), 0 < a → a < b → b < T →
    ∀ (Ω₀ : Set Eucl), IsOpen Ω₀ → ∀ hΩ₀Ω : closure Ω₀ ⊆ Ω,
    let hcf := native_compact_coordinate_coframe qV α hΩ hΩc hΩs hΩ₀Ω
    let η := hcf.choose
    let ξ := fun i : Fin (Module.finrank ℝ E) =>
      Chart.chartPullback I α (fun y : Eucl => η y * y i)
    let hξ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (ξ i) := fun i => (hcf.choose_spec.2.2.2.2.1 i).1
    let ν := timeMeasure T
    let μ₀ := (volume.restrict (Icc a b)).prod ((volume : Measure Eucl).restrict Ω₀)
    let R := chartRestrictionLp qV α hΩ.measurableSet hΩc hΩs 2
    let Q := R.comp (scalarH1ToL2 qV)
    let P := fun j => scalarChartPartial qV α hΩ hΩc hΩs j
    ∃ (B : Fin (Module.finrank ℝ E) → ℝ) (hB : ∀ i, 0 ≤ B i)
      (hb : ∀ i x, Real.sqrt (qV.inner x (gradFun qV (ξ i) x) (gradFun qV (ξ i) x)) ≤ B i),
    ∃ N : ℝ, 0 ≤ N ∧ ∀ Z : Test,
    ∃ v : Fin (Module.finrank ℝ E) → timeL2 (TensorH1Compl qV 0 0) T,
    ∃ Hess : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀,
    ∃ Dt : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀,
      (∑ i, (‖v i‖ ^ 2 + ‖Dt i‖ ^ 2 + ∑ j, ∑ l, ‖Hess i j l‖ ^ 2)) ≤ N ∧
      ∀ i,
        let U := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Q.compLpL 2 ν (v i))
        let DU := fun j => Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
          ((P j).compLpL 2 ν (v i))
        (∀ᵐ r ∂ν,
          (scalarH1ToL2 qV (v i r) =ᵐ[riemannianVolumeMeasure I V.val qV]
            fun x => riemannianVolumeDensity (g (pr r)) qV x *
              vectorL2GradientContraction qV (ξ i) (hξ i) (B i) (hB i) (hb i)
                (hc.choose V Z (pt r)) x) ∧
          (scalarH1ToL2 qV (v i r) =ᵐ[riemannianVolumeMeasure I V.val (g (pr r))]
            fun x => riemannianVolumeDensity (g (pr r)) qV x *
              vectorL2GradientContraction qV (ξ i) (hξ i) (B i) (hB i) (hb i)
                (hc.choose V Z (pt r)) x)) ∧
        (∀ j l, ∀ᵐ t ∂volume.restrict (Icc a b), _root_.DeGiorgi.HasWeakPartialDeriv l
          (fun y => Hess i j l (t, y)) (fun y => DU j (t, y)) Ω₀) ∧
        (∀ᵐ t ∂volume.restrict (Icc a b), MemWkp 2 2 (fun y => U (t, y)) Ω₀) ∧
        ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo a b ×ˢ Ω₀ →
          Integrable (fun p => U p * fderiv ℝ φ p (1, 0)) μ₀ ∧
          Integrable (fun p => Dt i p * φ p) μ₀ ∧
          (∫ p, U p * fderiv ℝ φ p (1, 0) ∂μ₀) = -∫ p, Dt i p * φ p ∂μ₀

set_option maxHeartbeats 4800000 in
-- Retained completed default-limit exhaustion normalizing the canonical witnesses.
/-- The same canonical row has simultaneous coordinate derivatives on every proper slab. -/
theorem native_canonical_coordinate_interior {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht)
    (hsp : nativeCanonicalVectorSpacetimeEquationContract S k hT ht hw) :
    nativeCanonicalCoordinateInteriorContract S k hT ht := by
  classical
  have hsc := native_canonical_scalar_spacetime S hS k hT hreg ht hw hsp
  unfold nativeCanonicalCoordinateInteriorContract
  intro q O _σ Test hc pt pr V qV g α Ω hΩ hΩc hΩs a b h0a hab hbT Ω₀ hΩ₀ hΩ₀Ω
    hcf η ξ hξ ν μ₀ R Q P
  have hξc (i) : HasCompactSupport (ξ i) := (hcf.choose_spec.2.2.2.2.1 i).2.1
  let F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V.val) hT := (hw V).choose
  obtain ⟨Nr, hNr, hregularity⟩ := native_reversed_scalar_interior_regularity
    (solutionOnRestrictOpen S V.val) (isSolutionOn_restrictOpen S hS V.val) qV hT hreg
    (fun r hr => F.metricBound (c - r)
      ⟨sub_le_sub_left hr.2 c, sub_le_self c hr.1⟩) α hΩ hΩc hΩs
    a b h0a hab hbT Ω₀ hΩ₀ hΩ₀Ω
  have hdata (i : Fin (Module.finrank ℝ E)) :
      ∃ (B : ℝ) (hB : 0 ≤ B)
        (hb : ∀ x, Real.sqrt (qV.inner x (gradFun qV (ξ i) x) (gradFun qV (ξ i) x)) ≤ B),
      ∃ N : ℝ, 0 ≤ N ∧ ∀ Z : Test,
      ∃ v : timeL2 (TensorH1Compl qV 0 0) T,
      ∃ f : timeL2 (Lp ℝ 2 (riemannianVolumeMeasure I V.val qV)) T,
        (‖v‖ ^ 2 + ‖f‖ ^ 2 ≤ N) ∧
        (∀ᵐ r ∂ν,
          (scalarH1ToL2 qV (v r) =ᵐ[riemannianVolumeMeasure I V.val qV]
            fun x => riemannianVolumeDensity (g (pr r)) qV x *
              vectorL2GradientContraction qV (ξ i) (hξ i) B hB hb
                (hc.choose V Z (pt r)) x) ∧
          (scalarH1ToL2 qV (v r) =ᵐ[riemannianVolumeMeasure I V.val (g (pr r))]
            fun x => riemannianVolumeDensity (g (pr r)) qV x *
              vectorL2GradientContraction qV (ξ i) (hξ i) B hB hb
                (hc.choose V Z (pt r)) x)) ∧
        nativeScalarSpacetimeTesting qV (fun r => g (c - r)) hT v f := by
    have hlocal := hsc V (ξ i) (hξ i) (hξc i)
    rcases hlocal with ⟨Bi, hlocal⟩
    rcases hlocal with ⟨hBi, hlocal⟩
    rcases hlocal with ⟨hbi, hrest⟩
    rcases hrest with ⟨X, _hX, hrest⟩
    rcases hrest with ⟨Fi, hrest⟩
    rcases hrest with ⟨Γ, _hΓ, hrest⟩
    rcases hrest with ⟨χ, hχ, _hχc, _hχs, _hχn, hrest⟩
    rcases hrest with ⟨Aχ, hAχ, haχ, hrest⟩
    rcases hrest with ⟨Ni, hNi, hZ⟩
    refine ⟨Bi, hBi, hbi, Ni, hNi, ?_⟩
    intro Z
    obtain ⟨v, Y, f, hnorm, _hY, hv, _hf, htest⟩ := hZ Z
    refine ⟨v, f, ?_, hv, ?_⟩
    · nlinarith only [hnorm, sq_nonneg ‖Y‖]
    · intro φ hφ hφc hφ0 hφT
      let K := Prod.snd '' tsupport φ
      have hK : IsCompact K := hφc.image continuous_snd
      have hsupp : ∀ r ∈ (univ : Set ℝ), tsupport (fun x => φ (r, x)) ⊆ K := by
        intro r _ x hx
        exact ⟨(r, x), tsupport_comp_subset_preimage φ
          (continuous_const.prodMk continuous_id) hx, rfl⟩
      exact htest univ isOpen_univ φ hφ.contMDiffOn K hK hsupp (subset_univ _)
        hφ0 hφT
  choose B hB hb Ns hNs hinputs using hdata
  let N := (1 + Nr) * ∑ i, Ns i
  have hNr0 : 0 ≤ Nr := zero_le_one.trans hNr
  have hN : 0 ≤ N := mul_nonneg (add_nonneg zero_le_one hNr0)
    (Finset.sum_nonneg fun i _ => hNs i)
  refine ⟨B, hB, hb, N, hN, ?_⟩
  intro Z
  choose v f hnorm hv htest using fun i => hinputs i Z
  have hder (i) := hregularity (v i) (f i) (htest i)
  choose G Hess Dt hbound _hG hWeak hW _hDt hTests using hder
  have hvn (i) : ‖v i‖ ^ 2 ≤ Ns i := by
    nlinarith only [hnorm i, sq_nonneg ‖f i‖]
  have hDn (i) : ‖Dt i‖ ^ 2 + (∑ j, ∑ l, ‖Hess i j l‖ ^ 2) ≤ Nr * Ns i := by
    calc
      _ ≤ ‖G i‖ ^ 2 + ‖Dt i‖ ^ 2 + ∑ j, ∑ l, ‖Hess i j l‖ ^ 2 := by
        linarith only [sq_nonneg ‖G i‖]
      _ ≤ Nr * (‖v i‖ ^ 2 + ‖f i‖ ^ 2) := hbound i
      _ ≤ Nr * Ns i := mul_le_mul_of_nonneg_left (hnorm i) hNr0
  have hcomponent (i) :
      ‖v i‖ ^ 2 + ‖Dt i‖ ^ 2 + (∑ j, ∑ l, ‖Hess i j l‖ ^ 2) ≤ (1 + Nr) * Ns i := by
    have he := add_le_add (hvn i) (hDn i)
    nlinarith only [he]
  refine ⟨v, Hess, Dt, ?_, ?_⟩
  · exact (Finset.sum_le_sum fun i _ => hcomponent i).trans_eq (Finset.mul_sum ..).symm
  · intro i U DU
    exact ⟨hv i, hWeak i, hW i, hTests i⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
