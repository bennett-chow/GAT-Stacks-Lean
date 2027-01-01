/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFullRowVectorDomination
import RicciFlow.Geometry.Flow.RicciFlow.VectorH1Evolution
import RicciFlow.Geometry.Flow.RicciFlow.VectorMassUniqueness

/-! # Linear native vector evolution dominated by the full conjugate row -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

theorem exists_native_open_dominated_vector_operators {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := (S.family.metric c).restrictOpen U
    let gf := fun t => (S.family.metric t).restrictOpen U
    let g := fun t => gf (c - t)
    let J := Icc (c - T) c
    let σ : Icc (0 : ℝ) T → J := fun t =>
      ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
    let tc : J := ⟨c, sub_le_self c hT.le, le_rfl⟩
    let pt := projIcc 0 T hT.le
    ∃ C B : ℝ, ∃ _hC : 1 ≤ C, ∃ _hB : 0 ≤ B,
    ∃ hb : ∀ s ∈ J, MetricUniformEquivalentOn (univ : Set U) q (gf s) C,
    ∃ hA : ∀ s ∈ J, VectorConnectionBound q (gf s) B,
    ∃ hR : ∀ s ∈ J, ∀ (x : U) (v : TangentSpace I x),
      |ricciTensor (gf s) x v v| ≤ C * (gf s).inner x v v,
    ∃ _hSc : ∀ s ∈ J, ∀ x : U, |metricScalarAt (gf s) x| ≤ C,
    let hf := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) =>
      (show c - t ∈ J from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    let hbRev := fun t ht => hb (c - t) (hf t ht)
    let hARev := fun t ht => hA (c - t) (hf t ht)
    let hRRev := fun t ht => hR (c - t) (hf t ht)
    let i := TensorH1ComplToTensorL2 q 1 0
    let mv := vectorMetricFamilyMass q g hbRev hARev
    let fv := vectorMetricFamilyFlux q g hbRev hARev hRRev
    let Jv := vectorL2FamilyMass q g hbRev
    let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hbRev t t.property)
    ∃ N : ∀ s : J, TensorL2 1 0 (gf s) → Lp ℝ 2 (riemannianVolumeMeasure I U (gf s)),
      (∀ s, LipschitzWith 1 (N s) ∧ ∀ a : SmoothCcTensor (gf s) 1 0,
        N s (a : TensorL2 1 0 (gf s)) =ᵐ[riemannianVolumeMeasure I U (gf s)]
          (fun x => Real.sqrt ((gf s).inner x (reconstructVectorField (gf s) a x)
            (reconstructVectorField (gf s) a x)))) ∧
      (∀ (s : J) (u : TensorL2 1 0 (gf s)), ‖N s u‖ = ‖u‖ ∧
        ∀ᵐ x ∂riemannianVolumeMeasure I U (gf s), 0 ≤ N s u x) ∧
      ∃ P : TensorL2 1 0 q →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q),
      ∃ Q : TensorL2 1 0 q →L[ℝ] timeL2 (TensorH1Compl q 1 0) T,
      ∃ A : ℝ, 1 ≤ A ∧ ∀ u : TensorL2 1 0 q,
        ‖Q u‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
        ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
          (p.toFun =ᵐ[timeMeasure T] fun t => mv (pt t) (Q u t)) ∧
          (p.deriv =ᵐ[timeMeasure T] fun t => fv (pt t) (Q u t)) ∧
          p.initial = (innerSL ℝ u).comp i ∧
          (P u) ⟨0, le_rfl, hT.le⟩ = u ∧
          ((fun t => (P u) (pt t)) =ᵐ[timeMeasure T] fun t => i (Q u t)) ∧
          (∀ t a, Jv t ((P u) t) (i a) = p.toFun t a) ∧
          ((∀ᵐ x ∂riemannianVolumeMeasure I U q, N tc u x ≤ k c (x : M)) →
            ∀ t : Icc (0 : ℝ) T,
              (∀ᵐ x ∂riemannianVolumeMeasure I U q,
                N (σ t) (Ft t ((P u) t)) x ≤ k (c - t) (x : M)) ∧
              (∀ᵐ x ∂riemannianVolumeMeasure I U (g t),
                N (σ t) (Ft t ((P u) t)) x ≤ k (c - t) (x : M))) := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ q gf g J σ tc pt
  obtain ⟨C, B, hC, hB, hb, hA, hR, hSc, N, hN, hNnorm, hdom⟩ :=
    exists_native_open_full_row_dominated_vector S hS k hk hpos hheat hK U hUK hT hreg
  refine ⟨C, B, hC, hB, hb, hA, hR, hSc, ?_⟩
  intro hf hbRev hARev hRRev i mv fv Jv Ft
  have hScRev : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : U, |metricScalarAt (g t) x| ≤ C :=
    fun t ht x => hSc (c - t) (hf t ht) x
  have hPQ := exists_native_vector_h1_evolution (solutionOnRestrictOpen S U)
    (isSolutionOn_restrictOpen S hS U) hT (zero_le_one.trans hC) (zero_le_one.trans hC)
    hreg hbRev hARev hRRev hScRev
  dsimp only [solutionOnRestrictOpen, SolutionOn.family] at hPQ
  obtain ⟨P, Q, A, hA1, hPQ⟩ := hPQ
  refine ⟨N, hN, hNnorm, P, Q, A, hA1, ?_⟩
  intro u
  obtain ⟨hQu, p, hp, hd, hp0, hva, hvp, hv0, _hId, _he⟩ := hPQ u
  refine ⟨hQu, p, hp, hd, hp0, hv0, hva, hvp, ?_⟩
  intro hu
  obtain ⟨Vd, pd, vd, hpd, hdd, hpd0, _hvd0, _hvda, hvdp, hdomb⟩ := hdom u hu
  have hsame := native_vector_mass_trace_unique (solutionOnRestrictOpen S U)
    (isSolutionOn_restrictOpen S hS U) hT (zero_le_one.trans hC) (zero_le_one.trans hC)
    hreg hbRev hARev hRRev hScRev (Q u) Vd p pd hp hpd hd hdd
    (hp0.trans hpd0.symm) (P u) vd (P u).continuous vd.continuous hvp hvdp
  exact hsame.symm ▸ hdomb

end DifferentialGeometry.PDE.RicciFlow
