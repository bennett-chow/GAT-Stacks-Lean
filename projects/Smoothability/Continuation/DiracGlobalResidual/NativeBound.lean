import Continuation.DiracGlobalResidual.Support
import Continuation.DiracGaussianCutoff.NativeFamily
import Continuation.DiracCompactSpinor.All
import Continuation.DiracResidualDecay.All
import Continuation.DiracGaussianDecay.PhasePositivity
import Continuation.DiracResidualBounds.UniformBounds
import Continuation.DiracResidualPolynomial.CoefficientScaling

/-! Global residual bounds for the original finite spinor parametrices. -/

noncomputable section

open Bundle Filter Set IndexTheory.Index TauCeti.Manifold
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [Nonempty M]
  {s : TangentSpinLift I M}

private local instance consumerSpinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance consumerSpinorRealSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance consumerSpinorComplexSpace (x : M) : NormedSpace ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ S)
private local instance consumerSpinorTower (x : M) :
    IsScalarTower ℝ ℂ (s.spinorCore.Fiber x) := inferInstanceAs (IsScalarTower ℝ ℂ S)
private local instance consumerSpinorFinite (x : M) : FiniteDimensional ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℂ S)
private local instance consumerSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance consumerSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance consumerSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M] in
private def cutoffResidualEnergy (η : M → ℝ)
    (Q : ℝ → ∀ x, s.spinorCore.Fiber x) (t : ℝ) (j : ℕ) (q : M) : ℝ :=
  let L := fun ψ x => rawBundleConnLap s.metric s.spinConnection ψ x -
    s.spinCurvatureEndomorphism x (ψ x)
  let R := fun x => deriv (fun u => η x • Q u x) t - L (fun x => η x • Q t x) x
  let w := ((L^[j]) R) q
  (s.spinorHermitianFiber q w w).re

omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M] in
private theorem iterate_cutoff_residual_eq_monomial
    {U : Set M} (hU : IsOpen U) (η e : M → ℝ)
    (a : ℕ → ∀ x, s.spinorCore.Fiber x) (σ : ∀ x, s.spinorCore.Fiber x)
    (N : ℕ) {t : ℝ} (ht : 0 < t) (j : ℕ)
    (hη : ∀ x ∈ U, η x = 1)
    (he : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ e U)
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun x => TotalSpace.mk' S x (σ x)) U)
    (hQ : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun x => TotalSpace.mk' S x (η x • bundleGaussianPolynomial 4 e a N t x)) U)
    (hres : ∀ x ∈ U,
      deriv (fun u => bundleGaussianPolynomial 4 e a N u x) t -
        (rawBundleConnLap s.metric s.spinConnection (bundleGaussianPolynomial 4 e a N t) x -
          s.spinCurvatureEndomorphism x (bundleGaussianPolynomial 4 e a N t x)) =
        (-((4 * Real.pi * t) ^ (-(4 : ℝ) / 2) * Real.exp (-e x / (2 * t))) * t ^ N) • σ x)
    {q : M} (hq : q ∈ U) :
    let L := fun ψ x => rawBundleConnLap s.metric s.spinConnection ψ x -
      s.spinCurvatureEndomorphism x (ψ x)
    let Q := fun u x => η x • bundleGaussianPolynomial 4 e a N u x
    let R := fun x => deriv (fun u => Q u x) t - L (Q t) x
    ((L^[j]) R) q = ((L^[j]) (fun x => -(((4 * Real.pi * t) ^ 2)⁻¹ * t ^ N) •
      (Real.exp (-e x / (2 * t)) • σ x))) q := by
  let L := fun ψ x => rawBundleConnLap s.metric s.spinConnection ψ x -
    s.spinCurvatureEndomorphism x (ψ x)
  let P := bundleGaussianPolynomial 4 e a N
  let Q := fun u x => η x • P u x
  let R := fun x => deriv (fun u => Q u x) t - L (Q t) x
  let w := fun x => -(((4 * Real.pi * t) ^ 2)⁻¹ * t ^ N) •
    (Real.exp (-e x / (2 * t)) • σ x)
  have hQP : ∀ u x, x ∈ U → Q u x = P u x := by
    intro u x hx
    dsimp only [Q]
    rw [hη x hx, one_smul]
  have hLP : ∀ x ∈ U, L (Q t) x = L (P t) x := by
    intro x hx
    simpa only [Function.iterate_one] using!
      originalHeatOperator_iterate_congr_of_eqOn s hU hQ (hQP t) 1 hx
  have hw : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun x => TotalSpace.mk' S x (w x)) U :=
    contMDiffOn_const.smul_totalSpace (F := S) (V := s.spinorCore.Fiber)
      ((Real.contDiff_exp.contMDiff.comp_contMDiffOn
        (he.neg.div_const (2 * t))).smul_totalSpace hσ)
  have hwR : ∀ x ∈ U, w x = R x := by
    intro x hx
    have hdt : (fun u => Q u x) = (fun u => P u x) := funext (fun u => hQP u x hx)
    have hR : R x = deriv (fun u => P u x) t - L (P t) x := by
      dsimp only [R]
      rw [hdt, hLP x hx]
    have hh := hres x hx
    have hexp : -(4 : ℝ) / 2 = -(2 : ℝ) := by norm_num
    simp only [hexp, Real.rpow_neg (by positivity : 0 ≤ 4 * Real.pi * t),
      Real.rpow_two] at hh
    rw [hR]
    calc
      w x = (-(((4 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-e x / (2 * t))) * t ^ N) • σ x := by
        dsimp only [w]
        rw [smul_smul]
        congr 1
        ring
      _ = _ := hh.symm
  exact (originalHeatOperator_iterate_congr_of_eqOn s hU hw hwR j hq).symm

omit [MeasurableSpace M] [BorelSpace M] [Nonempty M] in
private theorem cutoff_residual_offDiagonal_bound
    (ρ : ℝ) {W : Set (M × M)} (hW : IsOpen W) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    (∀ x : M, IsNormalDomain I M x (Metric.ball 0 (8 * ρ))) →
    (∀ q ∈ W, q.2 ∈ riemannianExp I M q.1 '' Metric.ball 0 (8 * ρ)) →
    ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : M × M => normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2) W →
    ∀ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯, tsupport η ⊆ W →
    ∀ B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
    (∀ n, ContMDiff ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × M =>
        (⟨z.2, η (z.1.proj, z.2) • B n (z.1.proj, z.2) z.1.2⟩ :
          TotalSpace S s.spinorCore.Fiber))) →
    ∀ {V : Set (M × M)}, IsOpen V → (∀ x, (x, x) ∈ V) → ∀ N r : ℕ,
    ∃ A ≥ 0, ∀ x y (v : s.spinorCore.Fiber x),
      (s.spinorHermitianFiber x v v).re ≤ 1 → (x, y) ∈ tsupport η → (x, y) ∉ V →
      ∀ t ∈ Ioc (0 : ℝ) 1, ∀ j ≤ r,
        cutoffResidualEnergy (s := s) (fun z => η (x, z))
          (bundleGaussianPolynomial 4 (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
            (fun k z => B k (x, z) v) N) t j y ≤ A := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro hn hi hphase η hηsupp B hηBsm V hV hdV N r
  let D : Set ((ℝ × TotalSpace S s.spinorCore.Fiber) × M) :=
    {z | (z.1.2.proj, z.2) ∈ W}
  have hp : ContMDiff ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I) (I.prod I) ∞
      (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M => (z.1.2.proj, z.2)) :=
    (((Bundle.contMDiff_proj s.spinorCore.Fiber).comp contMDiff_snd).comp
      contMDiff_fst).prodMk contMDiff_snd
  let C : Set ((ℝ × TotalSpace S s.spinorCore.Fiber) × M) :=
    ((Icc (0 : ℝ) 1 ×ˢ {z | (s.spinorHermitianFiber z.proj z.2 z.2).re ≤ 1}) ×ˢ univ) ∩
      {z | (z.1.2.proj, z.2) ∈ tsupport η ∩ Vᶜ}
  have hC : IsCompact C := IsCompact.inter_right
    ((isCompact_Icc.prod (s.isCompact_spinorHermitianFiber_sublevel 1)).prod isCompact_univ)
    (((isClosed_tsupport η).inter hV.isClosed_compl).preimage hp.continuous)
  have hCD : C ⊆ D := fun _ hz => hηsupp hz.2.1
  have hD : IsOpen D := hW.preimage hp.continuous
  have he : ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M =>
        normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ)) z.2) D := by
    simpa only [Function.comp_apply] using! hphase.comp hp.contMDiffOn (fun _ hz => hz)
  have ha (k : ℕ) : ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I)
      (I.prod 𝓘(ℝ, S)) ∞
      (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M =>
        (⟨z.2, η (z.1.2.proj, z.2) • B k (z.1.2.proj, z.2) z.1.2.2⟩ :
          TotalSpace S s.spinorCore.Fiber)) D :=
    ((hηBsm k).comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffOn
  have heik : ∀ z ∈ D, inner ℝ
      (mgradient I (normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ))) z.2)
      (mgradient I (normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ))) z.2) =
      2 * normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ)) z.2 := by
    intro z hz
    rw [real_inner_self_eq_norm_sq]
    exact norm_mgradient_normalPhase_sq (hn z.1.2.proj) (hi (z.1.2.proj, z.2) hz)
  have hpos : ∀ z ∈ C,
      0 < normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ)) z.2 := by
    intro z hz
    apply (normalPhase_pos_iff (hn z.1.2.proj) (hi (z.1.2.proj, z.2) (hCD hz))).mpr
    intro heq
    apply hz.2.2
    rw [heq]
    exact hdV z.1.2.proj
  have hgap : ∃ d > 0, ∀ z ∈ C,
      d ≤ normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ)) z.2 := by
    rcases C.eq_empty_or_nonempty with hzero | hne
    · refine ⟨1, by norm_num, ?_⟩
      simp only [hzero, notMem_empty, false_implies, implies_true]
    · obtain ⟨z, hz, hmin⟩ := hC.exists_isMinOn hne (he.continuousOn.mono hCD)
      exact ⟨_, hpos z hz, fun q hq => hmin hq⟩
  obtain ⟨d, hd, hgap⟩ := hgap
  obtain ⟨A, hA, hbound⟩ :=
    exists_compact_bound_iterate_originalHeatOperator_gaussian_residual_offDiagonal
      (IP := 𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))) s hD
      (e := fun p y => normalPhase (I := I) p.2.proj (Metric.ball 0 (8 * ρ)) y)
      (τ := fun p => p.1) he (contMDiff_fst.comp contMDiff_fst).contMDiffOn
      (a := fun k p y => η (p.2.proj, y) • B k (p.2.proj, y) p.2.2) N
      (fun k _ => ha k) hC hCD hd hgap r 0 1 heik
  refine ⟨A, hA, ?_⟩
  intro x y v hv hxy hxyV t ht j hj
  have hz : ((t, (⟨x, v⟩ : TotalSpace S s.spinorCore.Fiber)), y) ∈ C :=
    ⟨⟨⟨⟨ht.1.le, ht.2⟩, hv⟩, mem_univ y⟩, hxy, hxyV⟩
  have hb := hbound ((t, (⟨x, v⟩ : TotalSpace S s.spinorCore.Fiber)), y) hz ht j hj
  have hQ : bundleGaussianPolynomial 4
      (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
      (fun k z => η (x, z) • B k (x, z) v) N =
      fun u z => η (x, z) • bundleGaussianPolynomial 4
        (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
        (fun k w => B k (x, w) v) N u z := by
    funext u z
    exact bundleGaussianPolynomial_smul_coefficients _ _ _ _ _ _ _
  dsimp only at hb
  erw [hQ] at hb
  simpa only [cutoffResidualEnergy, Real.rpow_zero, mul_one] using! hb


omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M] in
private theorem cutoff_residual_near_diagonal
    (ρ : ℝ) {W V : Set (M × M)} (hV : IsOpen V) (hVW : V ⊆ W)
    (η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯) (hηV : ∀ q ∈ V, η q = 1)
    (B F : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
    (N : ℕ) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : M × M => normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2) W →
    ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × M =>
        (⟨z.2, F N (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
          {z | (z.1.proj, z.2) ∈ W} →
    (∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1, ∀ t : ℝ, 0 < t →
      let P := bundleGaussianPolynomial 4
        (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) (fun k y => B k (q.1, y) v) N
      deriv (fun u => P u q.2) t -
        (rawBundleConnLap s.metric s.spinConnection (P t) q.2 -
          s.spinCurvatureEndomorphism q.2 (P t q.2)) =
          (-((4 * Real.pi * t) ^ (-(4 : ℝ) / 2) *
            Real.exp (-normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2 / (2 * t))) *
              t ^ N) • F N q v) →
    (∀ t, ContMDiff ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × M =>
        (⟨z.2, η (z.1.proj, z.2) • bundleGaussianPolynomial 4
          (normalPhase (I := I) z.1.proj (Metric.ball 0 (8 * ρ)))
          (fun k y => B k (z.1.proj, y) z.1.2) N t z.2⟩ : TotalSpace S s.spinorCore.Fiber))) →
    ∀ x y (v : s.spinorCore.Fiber x) (t : ℝ), 0 < t → ∀ j : ℕ, (x, y) ∈ V →
      let L := fun ψ z => rawBundleConnLap s.metric s.spinConnection ψ z -
        s.spinCurvatureEndomorphism z (ψ z)
      let Q := fun u z => η (x, z) • bundleGaussianPolynomial 4
        (normalPhase (I := I) x (Metric.ball 0 (8 * ρ))) (fun k w => B k (x, w) v) N u z
      let R := fun z => deriv (fun u => Q u z) t - L (Q t) z
      ((L^[j]) R) y = ((L^[j]) (fun z => -(((4 * Real.pi * t) ^ 2)⁻¹ * t ^ N) •
        (Real.exp (-normalPhase (I := I) x (Metric.ball 0 (8 * ρ)) z / (2 * t)) •
          F N (x, z) v))) y := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro hphase hFsm hres hgauss x y v t ht j hxyV
  let P : ℝ → ∀ z : M, s.spinorCore.Fiber z := bundleGaussianPolynomial 4
    (normalPhase (I := I) x (Metric.ball 0 (8 * ρ))) (fun k z => B k (x, z) v) N
  let Q : ℝ → ∀ z : M, s.spinorCore.Fiber z := fun u z => η (x, z) • P u z
  let Ux : Set M := {z | (x, z) ∈ V}
  have hUx : IsOpen Ux := hV.preimage (continuous_const.prodMk continuous_id)
  have hQs : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun z => (⟨z, Q t z⟩ : TotalSpace S s.spinorCore.Fiber)) Ux :=
    ((hgauss t).comp
      ((contMDiff_const (c := (⟨x, v⟩ : TotalSpace S s.spinorCore.Fiber))).prodMk
        contMDiff_id)).contMDiffOn
  have heU : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (normalPhase (I := I) x (Metric.ball 0 (8 * ρ))) Ux := by
    simpa only [Function.comp_apply] using! hphase.comp (s := Ux)
      (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hz => hVW hz)
  have hFU : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun z => (⟨z, F N (x, z) v⟩ : TotalSpace S s.spinorCore.Fiber)) Ux :=
    hFsm.comp (s := Ux) ((contMDiffOn_const
      (c := (⟨x, v⟩ : TotalSpace S s.spinorCore.Fiber))).prodMk contMDiffOn_id)
      (fun _ hz => hVW hz)
  have hiter := iterate_cutoff_residual_eq_monomial (s := s) (t := t) (q := y)
    hUx (fun z => η (x, z))
    (normalPhase (I := I) x (Metric.ball 0 (8 * ρ))) (fun k z => B k (x, z) v)
    (fun z => F N (x, z) v) N ht j (fun z hz => hηV (x, z) hz) heU hFU hQs
    (fun z hz => by
      have hh := hres (x, z) (hVW hz) v t ht
      dsimp only at hh
      simpa only using! hh) hxyV
  simpa only using! hiter

omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M] in
private theorem cutoff_residual_near_diagonal_bound
    (ρ : ℝ) {W V : Set (M × M)} (hV : IsOpen V) (hVW : V ⊆ W)
    (η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯) (hηV : ∀ q ∈ V, η q = 1)
    (B F : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
    (N : ℕ) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : M × M => normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2) W →
    ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × M =>
        (⟨z.2, F N (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
          {z | (z.1.proj, z.2) ∈ W} →
    (∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1, ∀ t : ℝ, 0 < t →
      let P := bundleGaussianPolynomial 4
        (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) (fun k y => B k (q.1, y) v) N
      deriv (fun u => P u q.2) t -
        (rawBundleConnLap s.metric s.spinConnection (P t) q.2 -
          s.spinCurvatureEndomorphism q.2 (P t q.2)) =
          (-((4 * Real.pi * t) ^ (-(4 : ℝ) / 2) *
            Real.exp (-normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2 / (2 * t))) *
              t ^ N) • F N q v) →
    (∀ t, ContMDiff ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × M =>
        (⟨z.2, η (z.1.proj, z.2) • bundleGaussianPolynomial 4
          (normalPhase (I := I) z.1.proj (Metric.ball 0 (8 * ρ)))
          (fun k y => B k (z.1.proj, y) z.1.2) N t z.2⟩ : TotalSpace S s.spinorCore.Fiber))) →
    ∀ x y (v : s.spinorCore.Fiber x) (t : ℝ), 0 < t → ∀ j : ℕ, (x, y) ∈ V →
      ∀ A : ℝ,
      let L := fun ψ z => rawBundleConnLap s.metric s.spinConnection ψ z -
        s.spinCurvatureEndomorphism z (ψ z)
      let w := ((L^[j]) (fun z => -(((4 * Real.pi * t) ^ 2)⁻¹ * t ^ N) •
        (Real.exp (-normalPhase (I := I) x (Metric.ball 0 (8 * ρ)) z / (2 * t)) •
          F N (x, z) v))) y
      (s.spinorHermitianFiber y w w).re ≤ A →
        cutoffResidualEnergy (s := s) (fun z => η (x, z))
          (bundleGaussianPolynomial 4 (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
            (fun k z => B k (x, z) v) N) t j y ≤ A := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro hphase hFsm hres hgauss x y v t ht j hxyV A hb
  have hiter := cutoff_residual_near_diagonal (s := s) ρ hV hVW η hηV B F N
    hphase hFsm hres hgauss x y v t ht j hxyV
  have henergy := congrArg (fun w : s.spinorCore.Fiber y =>
    (s.spinorHermitianFiber y w w).re) hiter
  exact henergy.trans_le hb

omit [MeasurableSpace M] [BorelSpace M] [Nonempty M] in
private theorem source_monomial_uniform_bound
    (ρ : ℝ) {W : Set (M × M)} (hW : IsOpen W)
    (η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯) (hηsupp : tsupport η ⊆ W)
    (F : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
    (hFsm : ∀ n, ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × M =>
        (⟨z.2, F n (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
          {z | (z.1.proj, z.2) ∈ W})
    (N r : ℕ) (hN : 2 + 2 * r ≤ N) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    (∀ x : M, IsNormalDomain I M x (Metric.ball 0 (8 * ρ))) →
    (∀ q ∈ W, q.2 ∈ riemannianExp I M q.1 '' Metric.ball 0 (8 * ρ)) →
    ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : M × M => normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2) W →
    ∃ A ≥ 0, ∀ x y (v : s.spinorCore.Fiber x),
      (s.spinorHermitianFiber x v v).re ≤ 1 → (x, y) ∈ tsupport η →
      ∀ t ∈ Ioc (0 : ℝ) 1, ∀ j ≤ r,
        let L := fun ψ z => rawBundleConnLap s.metric s.spinConnection ψ z -
          s.spinCurvatureEndomorphism z (ψ z)
        let w := ((L^[j]) (fun z => -(((4 * Real.pi * t) ^ 2)⁻¹ * t ^ N) •
          (Real.exp (-normalPhase (I := I) x (Metric.ball 0 (8 * ρ)) z / (2 * t)) •
            F N (x, z) v))) y
        (s.spinorHermitianFiber y w w).re ≤ A := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro hn hi hphase
  let D : Set ((ℝ × TotalSpace S s.spinorCore.Fiber) × M) :=
    {z | (z.1.2.proj, z.2) ∈ W}
  have hp : ContMDiff ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I) (I.prod I) ∞
      (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M => (z.1.2.proj, z.2)) :=
    (((Bundle.contMDiff_proj s.spinorCore.Fiber).comp contMDiff_snd).comp
      contMDiff_fst).prodMk contMDiff_snd
  let C : Set ((ℝ × TotalSpace S s.spinorCore.Fiber) × M) :=
    ((Icc (0 : ℝ) 1 ×ˢ {z | (s.spinorHermitianFiber z.proj z.2 z.2).re ≤ 1}) ×ˢ univ) ∩
      {z | (z.1.2.proj, z.2) ∈ tsupport η}
  have hC : IsCompact C := IsCompact.inter_right
    ((isCompact_Icc.prod (s.isCompact_spinorHermitianFiber_sublevel 1)).prod isCompact_univ)
    ((isClosed_tsupport η).preimage hp.continuous)
  have hCD : C ⊆ D := fun _ hz => hηsupp hz.2
  have hD : IsOpen D := hW.preimage hp.continuous
  have he : ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M =>
        normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ)) z.2) D := by
    simpa only [Function.comp_apply] using! hphase.comp hp.contMDiffOn (fun _ hz => hz)
  have hF : ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))).prod I)
      (I.prod 𝓘(ℝ, S)) ∞
      (fun z : (ℝ × TotalSpace S s.spinorCore.Fiber) × M =>
        (⟨z.2, F N (z.1.2.proj, z.2) z.1.2.2⟩ : TotalSpace S s.spinorCore.Fiber)) D :=
    (hFsm N).comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      (fun _ hz => hz)
  have heik : ∀ z ∈ D, inner ℝ
      (mgradient I (normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ))) z.2)
      (mgradient I (normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ))) z.2) =
      2 * normalPhase (I := I) z.1.2.proj (Metric.ball 0 (8 * ρ)) z.2 := by
    intro z hz
    rw [real_inner_self_eq_norm_sq]
    exact norm_mgradient_normalPhase_sq (hn z.1.2.proj) (hi (z.1.2.proj, z.2) hz)
  obtain ⟨A, hA, hb⟩ :=
    exists_compact_uniform_bound_iterate_originalHeatOperator_gaussian_monomial
      (IP := 𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, S))) s hD
      (e := fun p y => normalPhase (I := I) p.2.proj (Metric.ball 0 (8 * ρ)) y)
      (τ := fun p => p.1) he (contMDiff_fst.comp contMDiff_fst).contMDiffOn
      (σ := fun p y => F N (p.2.proj, y) p.2.2) hF hC hCD N r hN heik
  refine ⟨A, hA, ?_⟩
  intro x y v hv hxy t ht j hj
  have hz : ((t, (⟨x, v⟩ : TotalSpace S s.spinorCore.Fiber)), y) ∈ C :=
    ⟨⟨⟨⟨ht.1.le, ht.2⟩, hv⟩, mem_univ y⟩, hxy⟩
  simpa only using! hb ((t, (⟨x, v⟩ : TotalSpace S s.spinorCore.Fiber)), y) hz ht j hj

omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M] in
private theorem cutoff_residual_outside_bound
    (η : M × M → ℝ) (x y : M) (Q : ℝ → ∀ z, s.spinorCore.Fiber z)
    (t : ℝ) (j : ℕ) (hxy : (x, y) ∉ tsupport η) {A : ℝ} (hA : 0 ≤ A) :
    cutoffResidualEnergy (s := s) (fun z => η (x, z)) Q t j y ≤ A := by
  have hηx : y ∉ tsupport (fun z => η (x, z)) := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    exact (notMem_tsupport_iff_eventuallyEq.mp hxy).comp_tendsto
      ((continuous_const.prodMk continuous_id).continuousAt (x := y))
  have hz := iterate_originalHeatResidual_eq_zero_of_notMem_tsupport s
    (fun z => η (x, z)) Q t j hηx
  have he := congrArg (fun w : s.spinorCore.Fiber y =>
    (s.spinorHermitianFiber y w w).re) hz
  have he' := he.trans_le (by simpa only [map_zero, Complex.zero_re] using hA)
  exact he'

private theorem bound_three_cases {p q : Prop} {v a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hnear : p → q → v ≤ a) (hfar : p → ¬q → v ≤ b) (hout : ¬p → v ≤ a + b) :
    v ≤ a + b := by
  by_cases hp : p
  · by_cases hq : q
    · exact (hnear hp hq).trans (le_add_of_nonneg_right hb)
    · exact (hfar hp hq).trans (le_add_of_nonneg_left ha)
  · exact hout hp

omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M] in
private theorem uniform_bound_of_cutoff_regions
    (ρ : ℝ) {W V : Set (M × M)} (hV : IsOpen V) (hVW : V ⊆ W)
    (η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯) (hηV : ∀ q ∈ V, η q = 1)
    (B F : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
    (N r : ℕ) (A₀ A₁ : ℝ) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : M × M => normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2) W →
    ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × M =>
        (⟨z.2, F N (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
          {z | (z.1.proj, z.2) ∈ W} →
    (∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1, ∀ t : ℝ, 0 < t →
      let P := bundleGaussianPolynomial 4
        (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) (fun k y => B k (q.1, y) v) N
      deriv (fun u => P u q.2) t -
        (rawBundleConnLap s.metric s.spinConnection (P t) q.2 -
          s.spinCurvatureEndomorphism q.2 (P t q.2)) =
          (-((4 * Real.pi * t) ^ (-(4 : ℝ) / 2) *
            Real.exp (-normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2 / (2 * t))) *
              t ^ N) • F N q v) →
    (∀ t, ContMDiff ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × M =>
        (⟨z.2, η (z.1.proj, z.2) • bundleGaussianPolynomial 4
          (normalPhase (I := I) z.1.proj (Metric.ball 0 (8 * ρ)))
          (fun k y => B k (z.1.proj, y) z.1.2) N t z.2⟩ : TotalSpace S s.spinorCore.Fiber))) →
    (∀ x y (v : s.spinorCore.Fiber x),
      (s.spinorHermitianFiber x v v).re ≤ 1 → (x, y) ∈ tsupport η →
      ∀ t ∈ Ioc (0 : ℝ) 1, ∀ j ≤ r,
        let L := fun ψ z => rawBundleConnLap s.metric s.spinConnection ψ z -
          s.spinCurvatureEndomorphism z (ψ z)
        let w := ((L^[j]) (fun z => -(((4 * Real.pi * t) ^ 2)⁻¹ * t ^ N) •
          (Real.exp (-normalPhase (I := I) x (Metric.ball 0 (8 * ρ)) z / (2 * t)) •
            F N (x, z) v))) y
        (s.spinorHermitianFiber y w w).re ≤ A₀) →
    (∀ x y (v : s.spinorCore.Fiber x),
      (s.spinorHermitianFiber x v v).re ≤ 1 → (x, y) ∈ tsupport η → (x, y) ∉ V →
      ∀ t ∈ Ioc (0 : ℝ) 1, ∀ j ≤ r,
        cutoffResidualEnergy (s := s) (fun z => η (x, z))
          (bundleGaussianPolynomial 4 (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
            (fun k z => B k (x, z) v) N) t j y ≤ A₁) →
    ∀ x y (v : s.spinorCore.Fiber x), (s.spinorHermitianFiber x v v).re ≤ 1 →
            ∀ t ∈ Ioc (0 : ℝ) 1, ∀ j ≤ r,
              cutoffResidualEnergy (s := s) (fun z => η (x, z))
                (bundleGaussianPolynomial 4 (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
                  (fun k z => B k (x, z) v) N) t j y ≤ A₀ + A₁ := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  intro _ hphase hFsm hres hgauss hnear hfar x y v hv t ht j hj
  apply bound_three_cases (p := (x, y) ∈ tsupport η) (q := (x, y) ∈ V) hA₀ hA₁
  · intro hxy hxyV
    exact cutoff_residual_near_diagonal_bound (s := s) ρ hV hVW
      η hηV B F N hphase hFsm hres hgauss x y v t ht.1 j hxyV A₀
      (hnear x y v hv hxy t ht j hj)
  · intro hxy hxyV
    exact hfar x y v hv hxy hxyV t ht j hj
  · intro hxy
    exact cutoff_residual_outside_bound (s := s) η x y
      (bundleGaussianPolynomial 4 (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
        (fun k z => B k (x, z) v) N) t j hxy (add_nonneg hA₀ hA₁)

omit [MeasurableSpace M] [BorelSpace M] [Nonempty M] in
private theorem global_residual_bound
    (ρ : ℝ) (W : Set (M × M)) (η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯)
    (B F : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    (IsOpen W ∧ (∀ x, (x, x) ∈ W) ∧
      (∀ x : M, IsNormalDomain I M x (Metric.ball 0 (8 * ρ))) ∧
      (∀ q ∈ W, q.2 ∈ riemannianExp I M q.1 '' Metric.ball 0 (8 * ρ)) ∧
      ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : M × M => normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2) W ∧
        (∀ᶠ q in 𝓝ˢ (diagonal M), η q = 1) ∧
        tsupport η ⊆ W ∧
        (∀ n, ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, F n (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
              {z | (z.1.proj, z.2) ∈ W}) ∧
        (∀ N q, q ∈ W → ∀ v : s.spinorCore.Fiber q.1, ∀ t : ℝ, 0 < t →
          let P : ℝ → ∀ z : M, s.spinorCore.Fiber z := bundleGaussianPolynomial 4
            (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)))
            (fun k y => B k (q.1, y) v) N
          deriv (fun r => P r q.2) t -
            (rawBundleConnLap s.metric s.spinConnection (P t) q.2 -
              s.spinCurvatureEndomorphism q.2 (P t q.2)) =
            (-((4 * Real.pi * t) ^ (-(4 : ℝ) / 2) *
              Real.exp (-normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2 / (2 * t))) *
                t ^ N) • F N q v) ∧
        (∀ n, ContMDiff ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, η (z.1.proj, z.2) • B n (z.1.proj, z.2) z.1.2⟩ :
              TotalSpace S s.spinorCore.Fiber))) ∧
        (∀ N t, ContMDiff ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, η (z.1.proj, z.2) • bundleGaussianPolynomial 4
              (normalPhase (I := I) z.1.proj (Metric.ball 0 (8 * ρ)))
              (fun k y => B k (z.1.proj, y) z.1.2) N t z.2⟩ :
                TotalSpace S s.spinorCore.Fiber)))) →
        ∀ N r : ℕ, 2 + 2 * r ≤ N → ∃ A ≥ 0,
          ∀ x y (v : s.spinorCore.Fiber x), (s.spinorHermitianFiber x v v).re ≤ 1 →
            ∀ t ∈ Ioc (0 : ℝ) 1, ∀ j ≤ r,
              cutoffResidualEnergy (s := s) (fun z => η (x, z))
                (bundleGaussianPolynomial 4 (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
                  (fun k z => B k (x, z) v) N) t j y ≤ A := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  intro _
  rintro ⟨hW, hdiag, hn, hi, hphase, hηone, hηsupp, hFsm, hres, hηBsm, hgauss⟩
  intro N r hN
  obtain ⟨V₀, hV₀, hdiagV₀, hηV₀⟩ := eventually_nhdsSet_iff_exists.mp hηone
  let V := V₀ ∩ W
  have hV : IsOpen V := hV₀.inter hW
  have hdV (x : M) : (x, x) ∈ V := ⟨hdiagV₀ rfl, hdiag x⟩
  have hηV (q : M × M) (hq : q ∈ V) : η q = 1 := hηV₀ q hq.1
  obtain ⟨A₀, hA₀, hnear⟩ := source_monomial_uniform_bound (s := s)
    ρ hW η hηsupp F hFsm N r hN hn hi hphase
  obtain ⟨A₁, hA₁, hfar⟩ := cutoff_residual_offDiagonal_bound (s := s)
    ρ hW hn hi hphase η hηsupp B hηBsm hV hdV N r
  refine ⟨A₀ + A₁, add_nonneg hA₀ hA₁, ?_⟩
  exact uniform_bound_of_cutoff_regions (s := s) ρ hV (fun _ hz => hz.2)
    η hηV B F N r A₀ A₁ hA₀ hA₁ hphase (hFsm N) (hres N) (hgauss N) hnear hfar


/-- The original cutoff Gaussian family has globally bounded full residual and every
prescribed finite range of heat-operator powers once the expansion order is large enough.
One bound controls all source and target points, unit input spinors and times in `(0,1]`;
the original coefficient recurrence, local residual identity and smoothness are retained. -/
theorem exists_spinor_gaussian_parametrix_with_global_residual_bound (c : s.SmoothFrameLiftCover) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∃ ρ > 0, ∃ W : Set (M × M), IsOpen W ∧ (∀ x, (x, x) ∈ W) ∧
      (∀ x : M, IsNormalDomain I M x (Metric.ball 0 (8 * ρ))) ∧
      (∀ q ∈ W, q.2 ∈ riemannianExp I M q.1 '' Metric.ball 0 (8 * ρ)) ∧
      ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : M × M => normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2) W ∧
      ∃ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯,
        (∀ᶠ q in 𝓝ˢ (diagonal M), η q = 1) ∧
        tsupport η ⊆ W ∧ (∀ q, η q ∈ Icc 0 1) ∧
      ∃ B F : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
        (∀ x, B 0 (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) ∧
        (∀ n q, B (n + 1) q = spinorRadialTransportIntegral s ρ n (B 0) (F n) q) ∧
        (∀ n q, q ∈ W → ∀ v : s.spinorCore.Fiber q.1,
          F n q v = rawBundleConnLap s.metric s.spinConnection (fun y => B n (q.1, y) v) q.2 -
            s.spinCurvatureEndomorphism q.2 (B n q v)) ∧
        (∀ n, ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, B n (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
              {z | (z.1.proj, z.2) ∈ W}) ∧
        (∀ n, ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, F n (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
              {z | (z.1.proj, z.2) ∈ W}) ∧
        (∀ N q, q ∈ W → ∀ v : s.spinorCore.Fiber q.1, ∀ t : ℝ, 0 < t →
          let P : ℝ → ∀ z : M, s.spinorCore.Fiber z := bundleGaussianPolynomial 4
            (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)))
            (fun k y => B k (q.1, y) v) N
          deriv (fun r => P r q.2) t -
            (rawBundleConnLap s.metric s.spinConnection (P t) q.2 -
              s.spinCurvatureEndomorphism q.2 (P t q.2)) =
            (-((4 * Real.pi * t) ^ (-(4 : ℝ) / 2) *
              Real.exp (-normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2 / (2 * t))) *
                t ^ N) • F N q v) ∧
        (∀ n, ContMDiff ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, η (z.1.proj, z.2) • B n (z.1.proj, z.2) z.1.2⟩ :
              TotalSpace S s.spinorCore.Fiber))) ∧
        (∀ N t, ContMDiff ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, η (z.1.proj, z.2) • bundleGaussianPolynomial 4
              (normalPhase (I := I) z.1.proj (Metric.ball 0 (8 * ρ)))
              (fun k y => B k (z.1.proj, y) z.1.2) N t z.2⟩ :
                TotalSpace S s.spinorCore.Fiber))) ∧
        ∀ N r : ℕ, 2 + 2 * r ≤ N → ∃ A ≥ 0,
          ∀ x y (v : s.spinorCore.Fiber x), (s.spinorHermitianFiber x v v).re ≤ 1 →
            ∀ t ∈ Ioc (0 : ℝ) 1, ∀ j ≤ r,
              let L := fun ψ z => rawBundleConnLap s.metric s.spinConnection ψ z -
                s.spinCurvatureEndomorphism z (ψ z)
              let Q := fun u z => η (x, z) • bundleGaussianPolynomial 4
                (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
                (fun k w => B k (x, w) v) N u z
              let R : ∀ z : M, s.spinorCore.Fiber z :=
                fun z => deriv (fun u => Q u z) t - L (Q t) z
              let w := ((L^[j]) R) y
              (s.spinorHermitianFiber y w w).re ≤ A := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, W, hW, hdiag, hn, hi, hphase, η, hηone, hηsupp, hηrange,
      B, F, hB0, hrec, hsource, hBsm, hFsm, hres, hηBsm, hgauss⟩ :=
    exists_global_cutoff_spinor_gaussian_parametrix c
  refine ⟨ρ, hρ, W, hW, hdiag, hn, hi, hphase, η, hηone, hηsupp, hηrange,
    B, F, hB0, hrec, hsource, hBsm, hFsm, hres, hηBsm, hgauss, ?_⟩
  simpa only [cutoffResidualEnergy] using! global_residual_bound (s := s) ρ W η B F
    ⟨hW, hdiag, hn, hi, hphase, hηone, hηsupp, hFsm, hres, hηBsm, hgauss⟩

end Smoothability.SpinSpinCCompatibility
