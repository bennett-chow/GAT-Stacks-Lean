module

public import DifferentialGeometry.Analysis.Calculus.TimeJet.Matching
public import DifferentialGeometry.Analysis.Integration.Measure.Family.Continuity
public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.HeatPotential.Weak
public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.Comparison
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.MetricLaplacianDifference.FiniteSpan
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.Nonautonomous.ExactFormula
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.Nonautonomous.FiniteSpan
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.ScalarPath
public import DifferentialGeometry.Analysis.Spectral.Scalar.WeylBounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Regularity.DominatedConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.Equation
public import DifferentialGeometry.Geometry.Operator.Gradient.NormSquaredTime
public import DifferentialGeometry.Analysis.Parabolic.MassConservation
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.Parametric.ScalarSmulJet
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.ScalarComposition
public import DifferentialGeometry.Analysis.Integration.Measure.Family.VolumeVariation
public import DifferentialGeometry.Geometry.Curvature.Sections.Trace
public import DifferentialGeometry.Geometry.Metric.Volume.ChartTraceFrame
public import DGExt.Analysis.Parabolic.ForwardHeatGalerkin.Strong

/-!
# Forward Heat Galerkin: Classical Solutions, Finite Span, and Global Existence

Port of `ConjugateHeat/Galerkin/Classical.lean`, `Local.lean`, and `Span.lean` to the forward
heat equation `∂_s u = Δ_{g(T-s)} u`, together with global overlapping-interval existence and
endpoint `C¹` gradient continuity on arbitrary compact intervals.
-/

@[expose] public section

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq
   sq_unit_eval_le)
open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.RicciFlow.Entropy.Forward

open DifferentialGeometry.RicciFlow.Entropy

open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Geometry.Metric.Volume

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank Real E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem rev_gram_smooth
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam) (T : Real) {U : Set Real}
    (hU : Set.MapsTo (fun r : Real => T - r) U D.regular)
    (x₀ : M) (i j : Fin (Module.finrank Real E)) :
    ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      (fun p : Real × M =>
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
          ((reverseFamily (I := I) (M := M) (fwdFlow (I := I) g_fam) T).metric p.1)
          x₀ p.2 i j)
      (U ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
  let e := trivializationAt E (TangentSpace I) x₀
  change ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
    (fun p : Real × M =>
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
        ((reverseFamily (I := I) (M := M) (fwdFlow (I := I) g_fam) T).metric p.1)
        x₀ p.2 i j) (U ×ˢ e.baseSet)
  have hframe :
      IsLocalFrameOn I E ∞ (e.localFrame
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E)) e.baseSet :=
    e.isLocalFrameOn_localFrame_baseSet I ∞
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E)
  have hrev : ContMDiff (𝓘(Real, Real).prod I) (𝓘(Real, Real).prod I) ∞
      (fun p : Real × M => (T - p.1, p.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hmap : Set.MapsTo (fun p : Real × M => (T - p.1, p.2))
      (U ×ˢ e.baseSet) (D.regular ×ˢ e.baseSet) := by
    intro p hp
    exact ⟨hU hp.1, hp.2⟩
  have hcomp : ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
      ((fun q : Real × M =>
        (g_fam q.1).inner q.2
          (e.localFrame (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i q.2)
          (e.localFrame (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j q.2)) ∘
        fun p : Real × M => (T - p.1, p.2)) (U ×ˢ e.baseSet) :=
    (hG.frameCompSmooth
      (e.localFrame (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E)) hframe i
        j).comp hrev.contMDiffOn hmap
  refine hcomp.congr ?_
  intro p hp
  have hx : p.2 ∈ e.baseSet := hp.2
  simp only [Function.comp_apply,
    DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, reverse_metric]
  rw [e.localFrame_apply_of_mem_baseSet
    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) hx,
    e.localFrame_apply_of_mem_baseSet (DifferentialGeometry.Tensor.Coordinates.chartModelBasis
      E) hx]
  have hbasis (k : Fin (Module.finrank Real E)) :
      e.basisAt (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) hx k =
        DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ k p.2 := by
    unfold Bundle.Trivialization.basisAt
      DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber
    rw [Module.Basis.map_apply]
    exact congrFun (e.symm_continuousLinearEquivAt_eq hx)
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)
  rw [hbasis i, hbasis j]

omit [BoundarylessManifold I M] in
theorem fwdGalerkinLimExt_coeff
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (g_fam (T : Real)) 0 0}
    {V : Nat → Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    (hτ : 0 ≤ tau)
    (hlim : FwdIsConjGalerkinSubseq (I := I) (M := M)
      g_fam T tau u0 V phi ulim)
    (m : Nat) {t : Real} (ht : t ∈ Icc (0 : Real) tau)
    (i : Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0) :
    (fwdGalerkinLimExt hτ hlim m t).coeff i = ulim t i := by
  rw [fwdGalerkinLimExt_mem hτ hlim m ht]
  rfl

omit [BoundarylessManifold I M] in
theorem fwdGalerkinLimExt_zero
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (g_fam (T : Real)) 0 0}
    {V : Nat → Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    (hτ : 0 ≤ tau)
    (hlim : FwdIsConjGalerkinSubseq (I := I) (M := M)
      g_fam T tau u0 V phi ulim)
    (m : Nat) :
    fwdGalerkinLimExt hτ hlim m 0 =
      ccTensorToHs (I := I) (M := M)
        (g_fam (T : Real)) 0 (m : Real) u0 := by
  apply TensorHs.ext
  funext i
  rw [fwdGalerkinLimExt_coeff hτ hlim m ⟨le_rfl, hτ⟩,
    ccTensorToHs_coeff, hlim.lim_initial i]

theorem fwdGalerkinLim_jet_mass
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (g_fam (T : Real)) 0 0}
    {V : Nat → Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam) (hτ : 0 < tau)
    (hlim : FwdIsConjGalerkinSubseq (I := I) (M := M)
      g_fam T tau u0 V phi ulim) :
    ∃ tau' : Real, 0 < tau' ∧ tau' ≤ tau ∧
      ∀ ⦃a b : Real⦄, 0 < a → a ≤ b → b < tau' →
        (∀ i, ContDiffOn Real ∞ (fun t => ulim t i) (Icc a b)) ∧
        ∀ (j m : Nat),
          ∃ B : Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
              (g_fam (T : Real)) 0 0 → Real,
            Summable B ∧
            ∀ i, ∀ t ∈ Icc a b,
              tensorSobolevWeight (I := I) (M := M) i (m : Real) *
                (iteratedDeriv j (fun s => ulim s i) t) ^ 2 ≤ B i := by
  classical
  obtain ⟨tau', htau', htau'_tau, hsmooth⟩ :=
    fwdGalerkinLimExt_smooth (I := I) (M := M) hG hτ hlim
  let q : SmoothRiemannianMetric I M := g_fam (T : Real)
  have htail : EigenvalueTailSummable (I := I) (M := M) q 0 0 :=
    scalar_eigen_tail (I := I) (M := M) q
  obtain ⟨p, _hp, hpsum⟩ := htail
  refine ⟨tau', htau', htau'_tau, ?_⟩
  intro a b ha hab hb
  have hKsub : Icc a b ⊆ Ioo (0 : Real) tau' := by
    intro t ht
    exact ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have hcoeff_smooth (i : Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) q
    0 0) :
      ContDiffOn Real ∞ (fun t => ulim t i) (Icc a b) := by
    let L := tensorHsCoeffL (I := I) (M := M)
      (g := g_fam (T : Real)) (r := 0) (s := 0)
      (a := ((0 : Nat) : Real)) i
    have hcomp : ContDiffOn Real ∞
        (fun t => L (fwdGalerkinLimExt hτ.le hlim 0 t))
        (Ioo (0 : Real) tau') := by
      with_unfolding_all
        exact L.contDiff.comp_contDiffOn (hsmooth 0)
    have hcoeff_open : ContDiffOn Real ∞
        (fun t => ulim t i) (Ioo (0 : Real) tau') := by
      refine hcomp.congr ?_
      intro t ht
      simpa only [L, q, tensorHsCoeffL_apply] using
        (fwdGalerkinLimExt_coeff hτ.le hlim 0
          ⟨ht.1.le, ht.2.le.trans htau'_tau⟩ i).symm
    exact hcoeff_open.mono hKsub
  refine ⟨hcoeff_smooth, ?_⟩
  intro j m
  obtain ⟨k : Nat, hk⟩ := exists_nat_gt p
  have hmp : (m : Real) + p ≤ ((m + k : Nat) : Real) := by
    rw [Nat.cast_add]
    nlinarith
  let J := tensorHsInclusion (I := I) (M := M)
    (g := q) (r := 0) (s := 0) hmp
  let U : Real → TensorHs (I := I) (M := M) q 0 0 ((m : Real) + p) :=
    fun t => J (fwdGalerkinLimExt hτ.le hlim (m + k) t)
  have hU : ContDiffOn Real ∞ U (Ioo (0 : Real) tau') := by
    with_unfolding_all
      exact J.contDiff.comp_contDiffOn (hsmooth (m + k))
  let W : Real → TensorHs (I := I) (M := M) q 0 0 ((m : Real) + p) :=
    fun t => iteratedDeriv j U t
  have hWopen : ContinuousOn W (Ioo (0 : Real) tau') := by
    have hF : ContinuousOn (iteratedFDeriv Real j U)
        (Ioo (0 : Real) tau') :=
      ContinuousOn.continuousOn_iteratedFDeriv hU isOpen_Ioo
        (by exact_mod_cast le_top)
    have hE :=
      (ContinuousMultilinearMap.piFieldEquiv Real (Fin j)
        (TensorHs (I := I) (M := M) q 0 0 ((m : Real) + p))).symm.continuous
        |>.comp_continuousOn hF
    simpa only [W, iteratedDeriv_eq_equiv_comp, Function.comp_apply] using hE
  have hW : ContinuousOn W (Icc a b) := hWopen.mono hKsub
  let jet : Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) q 0 0 → Real →
    Real :=
    fun i t => iteratedDeriv j (fun s => ulim s i) t
  have hjet (i : Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) q 0 0)
      (t : Real) (ht : t ∈ Icc a b) :
      (W t).coeff i = jet i t := by
    have htO : t ∈ Ioo (0 : Real) tau' := hKsub ht
    let L := tensorHsCoeffL (I := I) (M := M)
      (g := q) (r := 0) (s := 0) (a := (m : Real) + p) i
    have hEq : Set.EqOn (fun z => L (U z)) (fun z => ulim z i)
        (Ioo (0 : Real) tau') := by
      intro z hz
      simpa only [L, U, J, q, tensorHsCoeffL_apply,
        tensorHsInclusion_coeff_apply] using
        fwdGalerkinLimExt_coeff hτ.le hlim (m + k)
          ⟨hz.1.le, hz.2.le.trans htau'_tau⟩ i
    have hUt : ContDiffWithinAt Real j U (Ioo (0 : Real) tau') t :=
      (hU t htO).of_le (by exact_mod_cast le_top)
    have hcomm := DifferentialGeometry.Analysis.iteratedDerivWithin_clm_comp
      L hUt (uniqueDiffOn_Ioo (0 : Real) tau') htO
    calc
      (W t).coeff i = L (iteratedDeriv j U t) := by
        simp only [W, L, tensorHsCoeffL_apply]
      _ = L (iteratedDerivWithin j U (Ioo (0 : Real) tau') t) :=
        congrArg L
          (iteratedDerivWithin_of_isOpen (f := U) isOpen_Ioo htO).symm
      _ = iteratedDerivWithin j (fun z => L (U z))
          (Ioo (0 : Real) tau') t := hcomm.symm
      _ = iteratedDerivWithin j (fun z => ulim z i)
          (Ioo (0 : Real) tau') t :=
        iteratedDerivWithin_congr hEq htO
      _ = iteratedDeriv j (fun z => ulim z i) t :=
        iteratedDerivWithin_of_isOpen isOpen_Ioo htO
      _ = jet i t := rfl
  have hneg : Summable (fun i : Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M :=
    M) q 0 0 =>
      tensorSobolevWeight (I := I) (M := M) i
        (-(((m : Real) + p) - (m : Real)))) := by
    simpa only [tensorSobolevWeight, sub_self, add_sub_cancel_left,
      neg_inj] using hpsum
  obtain ⟨B, hB, hB_le⟩ :=
    mass_le_of_compact (I := I) (M := M) q hneg isCompact_Icc W hW jet
      (fun t ht i => hjet i t ht)
  refine ⟨B, hB, ?_⟩
  intro i t ht
  simpa only [jet] using hB_le i t ht

omit [BoundarylessManifold I M] in
theorem fwdGalerkinLim_mass0
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (g_fam (T : Real)) 0 0}
    {V : Nat → Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    (hτ : 0 < tau)
    (hlim : FwdIsConjGalerkinSubseq (I := I) (M := M)
      g_fam T tau u0 V phi ulim) :
    ∀ m : Nat,
      ∃ B : Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
          (g_fam (T : Real)) 0 0 → Real,
        Summable B ∧
        ∀ i, ∀ t ∈ Icc (0 : Real) tau,
          tensorSobolevWeight (I := I) (M := M) i (m : Real) *
            (ulim t i) ^ 2 ≤ B i := by
  classical
  let q : SmoothRiemannianMetric I M := g_fam (T : Real)
  have htail : EigenvalueTailSummable (I := I) (M := M) q 0 0 :=
    scalar_eigen_tail (I := I) (M := M) q
  obtain ⟨p, _hp, hpsum⟩ := htail
  intro m
  obtain ⟨k : Nat, hk⟩ := exists_nat_gt p
  have hmp : (m : Real) + p ≤ ((m + k : Nat) : Real) := by
    rw [Nat.cast_add]
    nlinarith
  let J := tensorHsInclusion (I := I) (M := M)
    (g := q) (r := 0) (s := 0) hmp
  let W : Real → TensorHs (I := I) (M := M) q 0 0 ((m : Real) + p) :=
    fun t => J (fwdGalerkinLimExt hτ.le hlim (m + k) t)
  have hW : Continuous W := by
    with_unfolding_all
      exact J.continuous.comp (fwdGalerkinLimExt_cont hτ.le hlim (m + k))
  have hcoeff : ∀ t ∈ Icc (0 : Real) tau, ∀ i,
      (W t).coeff i = ulim t i := by
    intro t ht i
    simpa only [W, J, q, tensorHsInclusion_coeff_apply] using
      fwdGalerkinLimExt_coeff hτ.le hlim (m + k) ht i
  have hneg : Summable
      (fun i : Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) q 0 0 =>
        tensorSobolevWeight (I := I) (M := M) i
          (-(((m : Real) + p) - (m : Real)))) := by
    simpa only [tensorSobolevWeight, sub_self, add_sub_cancel_left,
      neg_inj] using hpsum
  exact mass_le_of_compact (I := I) (M := M) q hneg isCompact_Icc
    W hW.continuousOn (fun i t => ulim t i) hcoeff

omit [BoundarylessManifold I M] in
theorem fwdGalerkinLim_slice_cc
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (g_fam (T : Real)) 0 0}
    {V : Nat → Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    (hτ : 0 ≤ tau)
    (hlim : FwdIsConjGalerkinSubseq (I := I) (M := M)
      g_fam T tau u0 V phi ulim)
    {t : Real} (ht : t ∈ Icc (0 : Real) tau) :
    ∃ U : SmoothCcTensor (g_fam (T : Real)) 0 0,
      (∀ m : Nat,
        ccTensorToHs (I := I) (M := M)
            (g_fam (T : Real)) 0 (m : Real) U =
          fwdGalerkinLimExt hτ hlim m t) ∧
      scalarSpecSum (I := I) (M := M) (g_fam (T : Real))
          (fun i s => ulim s i) t =
        TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) U.toSection := by
  classical
  let hc := tensorResolventL2_isCompactOperator (I := I) (M := M)
    (g_fam (T : Real)) 0 0
  have h0 : 0 ≤ ((0 : Nat) : Real) := by positivity
  let u : TensorL2 0 0 (g_fam (T : Real)) :=
    tensorHsToL2 (I := I) (M := M)
      (g := g_fam (T : Real)) (r := 0) (s := 0)
      hc h0 (fwdGalerkinLimExt hτ hlim 0 t)
  have htail : EigenvalueTailSummable (I := I) (M := M)
      (g_fam (T : Real)) 0 0 :=
    scalar_eigen_tail (I := I) (M := M) (g_fam (T : Real))
  have hmem : ∀ σ : Real, ∀ hσ : 0 ≤ σ,
      ∃ v : TensorHs (I := I) (M := M)
          (g_fam (T : Real)) 0 0 σ,
        tensorHsToL2 (I := I) (M := M)
            (g := g_fam (T : Real)) (r := 0) (s := 0)
            hc hσ v = u := by
    intro σ hσ
    obtain ⟨m, hm⟩ := exists_nat_ge σ
    let J := tensorHsInclusion (I := I) (M := M)
      (g := g_fam (T : Real)) (r := 0) (s := 0) hm
    refine ⟨J (fwdGalerkinLimExt hτ hlim m t), ?_⟩
    let b :=
      Analysis.Parabolic.TensorSpectral.tensorResolventHilbertEigenbasisSigma
        (I := I) (M := M) hc
    apply b.repr.injective
    ext i
    change tensorL2Coeff (I := I) (M := M) hc
        (tensorHsToL2 (I := I) (M := M)
          (g := g_fam (T : Real)) (r := 0) (s := 0)
            hc hσ (J (fwdGalerkinLimExt hτ hlim m t))) i =
      tensorL2Coeff (I := I) (M := M) hc u i
    rw [tensorHsToL2_tensorL2Coeff, tensorHsInclusion_coeff_apply,
      fwdGalerkinLimExt_coeff hτ hlim m ht,
      show tensorL2Coeff (I := I) (M := M) hc u i = ulim t i by
        dsimp only [u]
        rw [tensorHsToL2_tensorL2Coeff]
        exact fwdGalerkinLimExt_coeff hτ hlim 0 ht i]
  have hgate : SpectralSmoothRealizesAsSmooth (I := I) (M := M)
      (g_fam (T : Real)) 0 0 :=
    spectralSmoothRealizesAsSmooth_of_eigenvalueTailSummable
      (I := I) (M := M) (g_fam (T : Real)) 0 0 htail
  obtain ⟨U, hU⟩ := hgate u hmem
  have hrealize (m : Nat) :
      ccTensorToHs (I := I) (M := M)
          (g_fam (T : Real)) 0 (m : Real) U =
        fwdGalerkinLimExt hτ hlim m t := by
    apply TensorHs.ext
    funext i
    rw [ccTensorToHs_coeff, SmoothCcTensor.toL2_apply, hU]
    dsimp only [u]
    rw [tensorHsToL2_tensorL2Coeff]
    calc
      (fwdGalerkinLimExt hτ hlim 0 t).coeff i = ulim t i :=
        fwdGalerkinLimExt_coeff hτ hlim 0 ht i
      _ = (fwdGalerkinLimExt hτ hlim m t).coeff i :=
        (fwdGalerkinLimExt_coeff hτ hlim m ht i).symm
  refine ⟨U, ?_, ?_⟩
  · intro m
    exact hrealize m
  · calc
      scalarSpecSum (I := I) (M := M) (g_fam (T : Real))
          (fun i s => ulim s i) t =
        scalarSpecSum (I := I) (M := M) (g_fam (T : Real))
          (fun i _ => tensorL2Coeff (I := I) (M := M) hc
            (SmoothCcTensor.toL2 U) i) 0 := by
            funext x
            unfold scalarSpecSum
            apply tsum_congr
            intro i
            have hcoeff : tensorL2Coeff (I := I) (M := M) hc
                (SmoothCcTensor.toL2 U) i = ulim t i := by
              rw [SmoothCcTensor.toL2_apply, hU]
              dsimp only [u]
              rw [tensorHsToL2_tensorL2Coeff]
              exact fwdGalerkinLimExt_coeff hτ hlim 0 ht i
            simp only [hcoeff]
      _ = TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) U.toSection := by
        simpa only [hc] using scalarSpec_cc (I := I) (M := M)
          (g_fam (T : Real)) U

omit [BoundarylessManifold I M] in
theorem fwdGalerkinLim_initial
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (g_fam (T : Real)) 0 0}
    {V : Nat → Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    (hlim : FwdIsConjGalerkinSubseq (I := I) (M := M)
      g_fam T tau u0 V phi ulim) :
    scalarSpecSum (I := I) (M := M) (g_fam (T : Real))
        (fun i t => ulim t i) 0 =
      TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) u0.toSection := by
  calc
    scalarSpecSum (I := I) (M := M) (g_fam (T : Real))
        (fun i t => ulim t i) 0 =
      scalarSpecSum (I := I) (M := M) (g_fam (T : Real))
        (fun i _ => tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            (g_fam (T : Real)) 0 0)
          (SmoothCcTensor.toL2 u0) i) 0 := by
      funext x
      unfold scalarSpecSum
      apply tsum_congr
      intro i
      change ulim 0 i * _ =
        tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            (g_fam (T : Real)) 0 0)
          (SmoothCcTensor.toL2 u0) i * _
      rw [hlim.lim_initial i]
    _ = TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) u0.toSection :=
      scalarSpec_cc (I := I) (M := M) (g_fam (T : Real)) u0

omit [BoundarylessManifold I M] in
theorem fwdGalerkinLim_d_zero
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (g_fam (T : Real)) 0 0}
    {V : Nat → Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    (hτ : 0 ≤ tau)
    (hlim : FwdIsConjGalerkinSubseq (I := I) (M := M)
      g_fam T tau u0 V phi ulim) (x : M) (X : TangentSpace I x) :
    Tendsto
      (fun t => mvfderiv (I := I)
        (scalarSpecSum (I := I) (M := M) (g_fam (T : Real))
          (fun i s => ulim s i) t) x X)
      (𝓝[Set.Icc (0 : Real) tau] 0)
      (𝓝 (mvfderiv (I := I)
        (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) u0.toSection) x X)) := by
  classical
  let q : SmoothRiemannianMetric I M := g_fam (T : Real)
  let f : Real → M → Real := fun t =>
    scalarSpecSum (I := I) (M := M) q (fun i s => ulim s i) t
  let f0 : Real := mvfderiv (I := I)
    (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) u0.toSection) x X
  let D0 : Nat := Module.finrank Real E / 2 + 2
  let N : Real → Real := fun t =>
    ‖fwdGalerkinLimExt hτ hlim D0 t - fwdGalerkinLimExt hτ hlim D0 0‖
  obtain ⟨C, hC, hgrad⟩ :=
    hs_grad_low2 (I := I) (M := M) q 0
  have hN : Tendsto N (𝓝[Set.Icc (0 : Real) tau] 0) (𝓝 0) := by
    have hc : Continuous (fun t =>
        ‖fwdGalerkinLimExt hτ hlim D0 t - fwdGalerkinLimExt hτ hlim D0 0‖) :=
      (fwdGalerkinLimExt_cont hτ hlim D0).sub continuous_const |>.norm
    rw [nhdsWithin]
    simpa only [N, sub_self, norm_zero] using
      (hc.tendsto 0).mono_left inf_le_left
  have hupper : Tendsto
      (fun t => q.inner x X X * (C * N t) ^ 2)
      (𝓝[Set.Icc (0 : Real) tau] 0) (𝓝 0) := by
    have hCN : Tendsto (fun t => C * N t)
        (𝓝[Set.Icc (0 : Real) tau] 0) (𝓝 0) := by
      simpa only [mul_zero] using hN.const_mul C
    have hQN : Tendsto (fun t => q.inner x X X * (C * N t) ^ 2)
        (𝓝[Set.Icc (0 : Real) tau] 0)
        (𝓝 (q.inner x X X * (0 : Real) ^ 2)) :=
      (hCN.pow 2).const_mul (q.inner x X X)
    convert hQN using 1
    norm_num
  have hsq : Tendsto (fun t => (mvfderiv (I := I) (f t) x X - f0) ^ 2)
      (𝓝[Set.Icc (0 : Real) tau] 0) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun t => sq_nonneg _) ?_ hupper
    filter_upwards [(@self_mem_nhdsWithin Real inferInstance 0
      (Set.Icc (0 : Real) tau))] with t ht
    obtain ⟨U, hUall, hUscalar⟩ :=
      fwdGalerkinLim_slice_cc (I := I) (M := M) hτ hlim ht
    let DU : SmoothCcTensor q 0 0 := U - u0
    have hscalar : mvfderiv (I := I) (f t) x X - f0 =
        mvfderiv (I := I)
          (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) DU.toSection) x X := by
      have hUsmooth := TensorRSField.scalar0_smooth
        (n := (∞ : WithTop ℕ∞)) U.toSection
      have h0smooth := TensorRSField.scalar0_smooth
        (n := (∞ : WithTop ℕ∞)) u0.toSection
      rw [show f t = TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) U.toSection by
        simpa only [f, q] using hUscalar]
      rw [show f0 = mvfderiv (I := I)
          (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) u0.toSection) x X by rfl]
      rw [← mvfderiv_sub_at (I := I) X
        (hUsmooth.mdifferentiable (by simp)).mdifferentiableAt
        (h0smooth.mdifferentiable (by simp)).mdifferentiableAt]
      apply congrArg (fun h : M → Real => mvfderiv (I := I) h x X)
      funext y
      simp only [DU, SmoothCcTensor.toSection_sub, TensorRSField.scalar0_sub,
        Pi.sub_apply]
    have hpoint := sq_unit_eval_le (I := I) (M := M) q x
      ((DifferentialGeometry.Analysis.Parabolic.TensorSpectral.covGrad
        (I := I) (M := M) q 0 0 DU).toSection x) X
    rw [Analysis.Parabolic.TensorSpectral.covGrad_scalar0_apply_eq_mvfderiv (I := I) (M := M) q
      DU x X] at hpoint
    have hDU : ccTensorToHs (I := I) (M := M) q 0 ((D0 : Nat) : Real) DU =
        fwdGalerkinLimExt hτ hlim D0 t - fwdGalerkinLimExt hτ hlim D0 0 := by
      have hU3 : ccTensorToHs (I := I) (M := M) q 0 ((D0 : Nat) : Real) U =
          fwdGalerkinLimExt hτ hlim D0 t := by
        simpa only [q] using hUall D0
      have h03 : ccTensorToHs (I := I) (M := M) q 0 ((D0 : Nat) : Real) u0 =
          fwdGalerkinLimExt hτ hlim D0 0 := by
        simpa only [q] using (fwdGalerkinLimExt_zero hτ hlim D0).symm
      dsimp only [DU]
      rw [← ccToHsLin_apply, map_sub, ccToHsLin_apply, ccToHsLin_apply,
        hU3, h03]
    rw [hscalar]
    calc
      (mvfderiv (I := I)
          (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) DU.toSection) x X) ^ 2
          ≤ q.inner x X X *
              riemannianFiberNormSq (I := I) (M := M) q 0 1 x
                ((DifferentialGeometry.Analysis.Parabolic.TensorSpectral.covGrad
                  (I := I) (M := M) q 0 0 DU).toSection x) := hpoint
      _ ≤ q.inner x X X *
          (C * ‖ccTensorToHs (I := I) (M := M) q 0 ((D0 : Nat) : Real) DU‖) ^ 2 :=
        mul_le_mul_of_nonneg_left ((hgrad DU).1 x)
          (DifferentialGeometry.metric_inner_self_nonneg
            (I := I) (M := M) q x X)
      _ = q.inner x X X * (C * N t) ^ 2 := by rw [hDU]
  have habs : Tendsto (fun t => |mvfderiv (I := I) (f t) x X - f0|)
      (𝓝[Set.Icc (0 : Real) tau] 0) (𝓝 0) := by
    with_unfolding_all
      simpa only [Function.comp_def, ← Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  have hzero : Tendsto (fun t => mvfderiv (I := I) (f t) x X - f0)
      (𝓝[Set.Icc (0 : Real) tau] 0) (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  simpa only [f, q, f0, sub_add_cancel, zero_add] using hzero.add_const f0

omit [BoundarylessManifold I M] in
theorem fwdGalerkinLim_d_joint
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (g_fam (T : Real)) 0 0}
    {V : Nat → Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    (hτ : 0 ≤ tau)
    (hlim : FwdIsConjGalerkinSubseq (I := I) (M := M)
      g_fam T tau u0 V phi ulim)
    (a : M) (i : Fin (Module.finrank Real E)) :
    ContinuousWithinAt
      (fun p : Real × M => mvfderiv (I := I)
        (scalarSpecSum (I := I) (M := M) (g_fam (T : Real))
          (fun k s => ulim s k) p.1) p.2
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) a i p.2))
      (Set.Icc (0 : Real) tau ×ˢ
        (trivializationAt E (TangentSpace I) a).baseSet)
      ((0 : Real), a) := by
  classical
  let q : SmoothRiemannianMetric I M := g_fam (T : Real)
  let e := trivializationAt E (TangentSpace I) a
  let Xf : (y : M) → TangentSpace I y := fun y =>
    DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) a i y
  let f : Real → M → Real := fun t =>
    scalarSpecSum (I := I) (M := M) q (fun k s => ulim s k) t
  let f0 : M → Real :=
    TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) u0.toSection
  let base : M → Real := fun y => mvfderiv (I := I) f0 y (Xf y)
  let D0 : Nat := Module.finrank Real E / 2 + 2
  let N : Real → Real := fun t =>
    ‖fwdGalerkinLimExt hτ hlim D0 t - fwdGalerkinLimExt hτ hlim D0 0‖
  let K : Set (Real × M) := Set.Icc (0 : Real) tau ×ˢ e.baseSet
  have hae : a ∈ e.baseSet := by
    simpa only [e] using
      mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) a
  have hfzero : f 0 = f0 := by
    simpa only [f, f0, q] using fwdGalerkinLim_initial (I := I) (M := M) hlim
  obtain ⟨C, hC, hgrad⟩ :=
    hs_grad_low2 (I := I) (M := M) q 0
  have hN0 : Tendsto N (𝓝 (0 : Real)) (𝓝 0) := by
    have hc : Continuous (fun t =>
        ‖fwdGalerkinLimExt hτ hlim D0 t - fwdGalerkinLimExt hτ hlim D0 0‖) :=
      (fwdGalerkinLimExt_cont hτ hlim D0).sub continuous_const |>.norm
    simpa only [N, sub_self, norm_zero] using hc.tendsto 0
  have hN : Tendsto (fun p : Real × M => N p.1)
      (𝓝[K] ((0 : Real), a)) (𝓝 0) :=
    hN0.comp (continuousAt_fst.mono_left inf_le_left)
  have hgram0 : ContinuousWithinAt
      (fun y : M => q.inner y (Xf y) (Xf y)) e.baseSet a := by
    simpa only [q, Xf, e, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply] using
      (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_entry_contMDiffOn (I := I) q a i
        i).continuousOn a hae
  have hmap : Set.MapsTo (fun p : Real × M => p.2) K e.baseSet := by
    intro p hp
    exact hp.2
  have hsndW : Tendsto (fun p : Real × M => p.2)
      (𝓝[K] ((0 : Real), a)) (𝓝[e.baseSet] a) :=
    (show ContinuousWithinAt (fun p : Real × M => p.2) K ((0 : Real), a) from
      continuousWithinAt_snd).tendsto_nhdsWithin hmap
  have hgram : Tendsto
      (fun p : Real × M => q.inner p.2 (Xf p.2) (Xf p.2))
      (𝓝[K] ((0 : Real), a))
      (𝓝 (q.inner a (Xf a) (Xf a))) := by
    with_unfolding_all
      exact hgram0.tendsto.comp hsndW
  have hupper : Tendsto
      (fun p : Real × M =>
        q.inner p.2 (Xf p.2) (Xf p.2) * (C * N p.1) ^ 2)
      (𝓝[K] ((0 : Real), a)) (𝓝 0) := by
    have hCN : Tendsto (fun p : Real × M => C * N p.1)
        (𝓝[K] ((0 : Real), a)) (𝓝 0) := by
      simpa only [mul_zero] using hN.const_mul C
    have hmul := hgram.mul (hCN.pow 2)
    convert hmul using 1
    norm_num
  have hsq : Tendsto
      (fun p : Real × M =>
        (mvfderiv (I := I) (f p.1) p.2 (Xf p.2) - base p.2) ^ 2)
      (𝓝[K] ((0 : Real), a)) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun p => sq_nonneg _) ?_ hupper
    filter_upwards [(@self_mem_nhdsWithin (Real × M) inferInstance
      ((0 : Real), a) K)] with p hp
    obtain ⟨U, hUall, hUscalar⟩ :=
      fwdGalerkinLim_slice_cc (I := I) (M := M) hτ hlim hp.1
    let DU : SmoothCcTensor q 0 0 := U - u0
    have hscalar :
        mvfderiv (I := I) (f p.1) p.2 (Xf p.2) - base p.2 =
          mvfderiv (I := I)
            (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) DU.toSection)
            p.2 (Xf p.2) := by
      have hUsmooth := TensorRSField.scalar0_smooth
        (n := (∞ : WithTop ℕ∞)) U.toSection
      have h0smooth := TensorRSField.scalar0_smooth
        (n := (∞ : WithTop ℕ∞)) u0.toSection
      rw [show f p.1 =
          TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) U.toSection by
        simpa only [f, q] using hUscalar]
      rw [show base p.2 = mvfderiv (I := I) f0 p.2 (Xf p.2) by rfl]
      rw [← mvfderiv_sub_at (I := I) (Xf p.2)
        (hUsmooth.mdifferentiable (by simp)).mdifferentiableAt
        (h0smooth.mdifferentiable (by simp)).mdifferentiableAt]
      apply congrArg (fun h : M → Real =>
        mvfderiv (I := I) h p.2 (Xf p.2))
      funext y
      simp only [DU, SmoothCcTensor.toSection_sub,
        TensorRSField.scalar0_sub, Pi.sub_apply]
    have hpoint := sq_unit_eval_le (I := I) (M := M) q p.2
      ((DifferentialGeometry.Analysis.Parabolic.TensorSpectral.covGrad
        (I := I) (M := M) q 0 0 DU).toSection p.2) (Xf p.2)
    rw [Analysis.Parabolic.TensorSpectral.covGrad_scalar0_apply_eq_mvfderiv (I := I) (M := M) q
      DU p.2 (Xf p.2)] at hpoint
    have hDU : ccTensorToHs (I := I) (M := M) q 0 ((D0 : Nat) : Real) DU =
        fwdGalerkinLimExt hτ hlim D0 p.1 - fwdGalerkinLimExt hτ hlim D0 0 := by
      have hU3 : ccTensorToHs (I := I) (M := M) q 0 ((D0 : Nat) : Real) U =
          fwdGalerkinLimExt hτ hlim D0 p.1 := by
        simpa only [q] using hUall D0
      have h03 : ccTensorToHs (I := I) (M := M) q 0 ((D0 : Nat) : Real) u0 =
          fwdGalerkinLimExt hτ hlim D0 0 := by
        simpa only [q] using (fwdGalerkinLimExt_zero hτ hlim D0).symm
      dsimp only [DU]
      rw [← ccToHsLin_apply, map_sub, ccToHsLin_apply, ccToHsLin_apply,
        hU3, h03]
    rw [hscalar]
    calc
      (mvfderiv (I := I)
          (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) DU.toSection)
          p.2 (Xf p.2)) ^ 2
          ≤ q.inner p.2 (Xf p.2) (Xf p.2) *
              riemannianFiberNormSq (I := I) (M := M) q 0 1 p.2
                ((DifferentialGeometry.Analysis.Parabolic.TensorSpectral.covGrad
                  (I := I) (M := M) q 0 0 DU).toSection p.2) := hpoint
      _ ≤ q.inner p.2 (Xf p.2) (Xf p.2) *
          (C * ‖ccTensorToHs (I := I) (M := M) q 0 ((D0 : Nat) : Real) DU‖) ^ 2 :=
        mul_le_mul_of_nonneg_left ((hgrad DU).1 p.2)
          (DifferentialGeometry.metric_inner_self_nonneg
            (I := I) (M := M) q p.2 (Xf p.2))
      _ = q.inner p.2 (Xf p.2) (Xf p.2) * (C * N p.1) ^ 2 := by
        rw [hDU]
  have herr : Tendsto
      (fun p : Real × M =>
        mvfderiv (I := I) (f p.1) p.2 (Xf p.2) - base p.2)
      (𝓝[K] ((0 : Real), a)) (𝓝 0) := by
    have habs : Tendsto
        (fun p : Real × M =>
          |mvfderiv (I := I) (f p.1) p.2 (Xf p.2) - base p.2|)
        (𝓝[K] ((0 : Real), a)) (𝓝 0) := by
      with_unfolding_all
        simpa only [Function.comp_def, ← Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
          Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  have hX : ContMDiffAt I (I.prod 𝓘(Real, E)) ∞
      (fun y : M => (⟨y, Xf y⟩ : TotalSpace E (TangentSpace I : M → Type _))) a := by
    have hmem : (trivializationAt E (TangentSpace I) a).baseSet ∈ 𝓝 a :=
      (trivializationAt E (TangentSpace I) a).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) a)
    exact (DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn (I := I) a
      i).contMDiffAt
      hmem
  have hbase0 : ContinuousAt base a := by
    exact (mvfderiv_apply_contMDiffAt_of_section (I := I)
      (TensorRSField.scalar0_smooth
        (n := (∞ : WithTop ℕ∞)) u0.toSection).contMDiffAt hX).continuousAt
  have hbase : Tendsto (fun p : Real × M => base p.2)
      (𝓝[K] ((0 : Real), a)) (𝓝 (base a)) := by
    have hsnd : Tendsto (fun p : Real × M => p.2)
        (𝓝[K] ((0 : Real), a)) (𝓝 a) :=
      (show ContinuousAt (fun p : Real × M => p.2) ((0 : Real), a) from
        continuousAt_snd).mono_left inf_le_left
    with_unfolding_all
      exact hbase0.tendsto.comp hsnd
  have hmain : Tendsto
      (fun p : Real × M => mvfderiv (I := I) (f p.1) p.2 (Xf p.2))
      (𝓝[K] ((0 : Real), a)) (𝓝 (base a)) := by
    simpa only [sub_add_cancel, zero_add] using herr.add hbase
  change Tendsto _ (𝓝[_] ((0 : Real), a)) (𝓝 _)
  simpa only [q, e, Xf, f, f0, base, K, hfzero] using hmain

omit [BoundarylessManifold I M] in
theorem fwdGalerkinLim_grad_zero
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    {T : D.RegularTime} {tau sigma : Real}
    {u0 : SmoothCcTensor (g_fam (T : Real)) 0 0}
    {V : Nat → Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (hτ : 0 ≤ tau)
    (hσ : 0 ≤ sigma) (hστ : sigma ≤ tau)
    (hmap : Set.MapsTo (fun r : Real => (T : Real) - r)
      (Set.Icc (0 : Real) sigma) D.regular)
    (hlim : FwdIsConjGalerkinSubseq (I := I) (M := M)
      g_fam T tau u0 V phi ulim) (a : M) :
    ContinuousWithinAt
      (fun p : Real × M =>
        let g := (reverseFamily (I := I) (M := M)
          (fwdFlow (I := I) g_fam) (T : Real)).metric p.1
        let u := scalarSpecSum (I := I) (M := M)
          (g_fam (T : Real)) (fun k s => ulim s k) p.1
        g.inner p.2 (gradientFun (I := I) g u p.2)
          (gradientFun (I := I) g u p.2))
      (Set.Icc (0 : Real) sigma ×ˢ (Set.univ : Set M))
      ((0 : Real), a) := by
  classical
  let G := reverseFamily (I := I) (M := M)
    (fwdFlow (I := I) g_fam) (T : Real)
  let e := trivializationAt E (TangentSpace I) a
  let f : Real → M → Real := fun t =>
    scalarSpecSum (I := I) (M := M) (g_fam (T : Real))
      (fun k s => ulim s k) t
  let L : Set (Real × M) := Set.Icc (0 : Real) sigma ×ˢ (Set.univ : Set M)
  let O : Set (Real × M) := (Set.univ : Set Real) ×ˢ e.baseSet
  let K : Set (Real × M) := Set.Icc (0 : Real) sigma ×ˢ e.baseSet
  let Gm : Real × M → Matrix (Fin (Module.finrank Real E))
      (Fin (Module.finrank Real E)) Real := fun p =>
    DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (G.metric p.1) a p.2
  let dF : Real × M → Fin (Module.finrank Real E) → Real := fun p i =>
    mvfderiv (I := I) (f p.1) p.2
      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) a i p.2)
  let rhs : Real × M → Real := fun p =>
    ∑ i, ∑ j, (Gm p)⁻¹ i j * dF p i * dF p j
  have hae : a ∈ e.baseSet := by
    simpa only [e] using
      mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) a
  have hp0 : ((0 : Real), a) ∈ K := by
    exact ⟨⟨le_rfl, hσ⟩, hae⟩
  have hGm : ContinuousWithinAt Gm K ((0 : Real), a) := by
    have hpi : ContinuousWithinAt
        (fun p => (fun i j => Gm p i j :
          Fin (Module.finrank Real E) → Fin (Module.finrank Real E) → Real))
        K ((0 : Real), a) := by
      rw [continuousWithinAt_pi]
      intro i
      rw [continuousWithinAt_pi]
      intro j
      exact (rev_gram_smooth (I := I) (M := M) hG (T : Real)
        hmap a i j).continuousOn ((0 : Real), a) hp0
    exact hpi
  have hdet : (Gm ((0 : Real), a)).det ≠ 0 := by
    exact ne_of_gt (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_det_pos (I := I)
      (G.metric 0) a hae)
  have hinvAt : ContinuousAt Inv.inv (Gm ((0 : Real), a)) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  have hinv : ContinuousWithinAt (fun p => (Gm p)⁻¹) K ((0 : Real), a) :=
    hinvAt.comp_continuousWithinAt hGm
  have hinvEntry (i j : Fin (Module.finrank Real E)) :
      ContinuousWithinAt (fun p => (Gm p)⁻¹ i j) K ((0 : Real), a) := by
    exact (continuousWithinAt_pi.mp (continuousWithinAt_pi.mp hinv i) j)
  have hdF (i : Fin (Module.finrank Real E)) :
      ContinuousWithinAt (fun p => dF p i) K ((0 : Real), a) := by
    have hjoint := fwdGalerkinLim_d_joint (I := I) (M := M) hτ hlim a i
    have hsub : Set.Icc (0 : Real) sigma ×ˢ
        (trivializationAt E (TangentSpace I) a).baseSet ⊆
        Set.Icc (0 : Real) tau ×ˢ
          (trivializationAt E (TangentSpace I) a).baseSet := by
      rintro ⟨t, x⟩ htx
      exact ⟨⟨htx.1.1, htx.1.2.trans hστ⟩, htx.2⟩
    simpa only [dF, f, K, e] using hjoint.mono hsub
  have hrhs : ContinuousWithinAt rhs K ((0 : Real), a) := by
    dsimp only [rhs]
    refine tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ => ?_
    exact ((hinvEntry i j).mul (hdF i)).mul (hdF j)
  have hnorm (p : Real × M) (hp : p ∈ K) :
      (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) (f p.1) p.2)
          (gradientFun (I := I) (G.metric p.1) (f p.1) p.2) = rhs p := by
    let df : Tensor0SSpace 1 I p.2 :=
      differential1FormFun (I := I) (f p.1) p.2
    have hsharp :
        cotangentSharp (I := I) (G.metric p.1) p.2 df =
          gradientFun (I := I) (G.metric p.1) (f p.1) p.2 := by
      apply tangentFlatLinear_injective (I := I) (G.metric p.1) p.2
      ext X
      change (G.metric p.1).inner p.2
          (cotangentSharp (I := I) (G.metric p.1) p.2 df) X =
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) (f p.1) p.2) X
      rw [cotangentSharp_inner, cotangentToDual_apply]
      exact differential1FormFun_apply_eq_inner_gradientFun
        (I := I) (G.metric p.1) (f p.1) p.2 X
    have hInv : MetricInverseInBasis (I := I) (G.metric p.1) p.2
        (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) a hp.2)
        (fun i j => (Gm p)⁻¹ i j) := by
      intro i j
      have hunit : IsUnit (Gm p).det := isUnit_iff_ne_zero.2
        (ne_of_gt (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_det_pos (I := I)
          (G.metric p.1) a hp.2))
      have hGb (i' j' : Fin (Module.finrank Real E)) :
          (G.metric p.1).inner p.2
              (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) a hp.2 i')
              (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) a hp.2 j') =
                Gm p i' j' := by
        rw [DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply,
          DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply]
        rfl
      constructor
      · have hmul : (∑ k, (Gm p)⁻¹ i k * Gm p k j) =
            ((Gm p)⁻¹ * Gm p) i j := (Matrix.mul_apply).symm
        rw [Finset.sum_congr rfl fun k _ => by rw [hGb k j], hmul,
          Matrix.nonsing_inv_mul (Gm p) hunit, Matrix.one_apply]
      · have hmul : (∑ k, Gm p i k * (Gm p)⁻¹ k j) =
            (Gm p * (Gm p)⁻¹) i j := (Matrix.mul_apply).symm
        rw [Finset.sum_congr rfl fun k _ => by rw [hGb i k], hmul,
          Matrix.mul_nonsing_inv (Gm p) hunit, Matrix.one_apply]
    calc
      (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) (f p.1) p.2)
          (gradientFun (I := I) (G.metric p.1) (f p.1) p.2) =
          cotangentInner (I := I) (G.metric p.1) p.2 df df := by
        rw [cotangentInner_eq_sharp, hsharp]
      _ = ∑ i, ∑ j, (Gm p)⁻¹ i j *
          cotangentToDual (I := I) df (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily
            (I := I) a hp.2 i) *
          cotangentToDual (I := I) df (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily
            (I := I) a hp.2 j) :=
        cotangentInner_eq_coord (I := I) (G.metric p.1) p.2
          (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) a hp.2) (fun i j
            => (Gm p)⁻¹ i j)
          hInv df df
      _ = rhs p := by
        dsimp only [rhs]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [df, dF, cotangentToDual_apply,
          differential1FormFun_apply_eq_mvfderiv,
            DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply]
  have hlocal : ContinuousWithinAt
      (fun p : Real × M =>
        (G.metric p.1).inner p.2
          (gradientFun (I := I) (G.metric p.1) (f p.1) p.2)
          (gradientFun (I := I) (G.metric p.1) (f p.1) p.2))
      K ((0 : Real), a) := by
    exact hrhs.congr (fun p hp => hnorm p hp) (hnorm ((0 : Real), a) hp0)
  have hKO : K = L ∩ O := by
    ext p
    simp only [K, L, O, Set.mem_prod, Set.mem_univ, and_true,
      Set.mem_inter_iff]
    tauto
  have hO : O ∈ 𝓝 ((0 : Real), a) := by
    exact (isOpen_univ.prod e.open_baseSet).mem_nhds ⟨Set.mem_univ _, hae⟩
  rw [hKO] at hlocal
  have hglobal := (continuousWithinAt_inter hO).mp hlocal
  simpa only [G, f, L, reverse_metric] using hglobal

theorem fwdGalerkinLim_joint_cont
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (g_fam (T : Real)) 0 0}
    {V : Nat → Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    (hτ : 0 < tau)
    (hlim : FwdIsConjGalerkinSubseq (I := I) (M := M)
      g_fam T tau u0 V phi ulim) :
    ContinuousOn
      (fun q : Real × M =>
        scalarSpecSum (I := I) (M := M) (g_fam (T : Real))
          (fun i t => ulim t i) q.1 q.2)
      (Icc (0 : Real) tau ×ˢ (Set.univ : Set M)) := by
  classical
  let q : SmoothRiemannianMetric I M := g_fam (T : Real)
  have htail : EigenvalueTailSummable (I := I) (M := M) q 0 0 :=
    scalar_eigen_tail (I := I) (M := M) q
  have hc : ∀ i : Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) q 0 0,
      ContDiffOn Real (0 : Nat) (fun t => ulim t i) Set.univ := by
    intro i
    exact contDiffOn_zero.mpr (hlim.lim_cont i).continuousOn
  have hmass : ∀ j : Nat, j ≤ 0 → ∀ m : Nat,
      ∃ B : Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) q 0 0 → Real,
        Summable B ∧
        ∀ i t, t ∈ Icc (0 : Real) tau →
          tensorSobolevWeight (I := I) (M := M) i (m : Real) *
            (iteratedDeriv j (fun s => ulim s i) t) ^ 2 ≤ B i := by
    intro j hj m
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    obtain ⟨B, hB, hB_le⟩ :=
      fwdGalerkinLim_mass0 (I := I) (M := M) hτ hlim m
    refine ⟨B, hB, ?_⟩
    intro i t ht
    simpa only [iteratedDeriv_zero] using hB_le i t ht
  exact (scalar_path_recon (I := I) (M := M) q htail hτ 0
    (fun i t => ulim t i) isOpen_univ (Set.subset_univ _) hc hmass).continuousOn

theorem fwdGalerkinLim_joint_smooth
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (g_fam (T : Real)) 0 0}
    {V : Nat → Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam) (hτ : 0 < tau)
    (hlim : FwdIsConjGalerkinSubseq (I := I) (M := M)
      g_fam T tau u0 V phi ulim) :
    ∃ tau' : Real, 0 < tau' ∧ tau' ≤ tau ∧
      ∀ ⦃a b : Real⦄, 0 < a → a < b → b < tau' → ∀ N : Nat,
        ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real) (N : Nat)
          (fun q : Real × M =>
            scalarSpecSum (I := I) (M := M) (g_fam (T : Real))
              (fun i t => ulim t i) q.1 q.2)
          (Icc a b ×ˢ (Set.univ : Set M)) := by
  classical
  obtain ⟨tau', htau', htau'_tau, hjet⟩ :=
    fwdGalerkinLim_jet_mass (I := I) (M := M) hG hτ hlim
  let q : SmoothRiemannianMetric I M := g_fam (T : Real)
  have htail : EigenvalueTailSummable (I := I) (M := M) q 0 0 :=
    scalar_eigen_tail (I := I) (M := M) q
  refine ⟨tau', htau', htau'_tau, ?_⟩
  intro a b ha hab hb N
  let a₀ : Real := a / 2
  let b₀ : Real := (b + tau') / 2
  have ha₀ : 0 < a₀ := by
    dsimp only [a₀]
    linarith
  have hab₀ : a₀ ≤ b₀ := by
    dsimp only [a₀, b₀]
    linarith
  have hb₀ : b₀ < tau' := by
    dsimp only [b₀]
    linarith
  obtain ⟨hcoeff, hmass⟩ := hjet ha₀ hab₀ hb₀
  have hinner : Icc a b ⊆ Ioo a₀ b₀ := by
    intro t ht
    constructor <;> dsimp only [a₀, b₀] <;> linarith [ht.1, ht.2]
  refine scalar_path_recon (I := I) (M := M) q htail hab N
    (fun i t => ulim t i) isOpen_Ioo hinner ?_ ?_
  · intro i
    exact ((hcoeff i).mono Ioo_subset_Icc_self).of_le
      (by exact_mod_cast le_top)
  · intro j _hj m
    obtain ⟨B, hB, hB_le⟩ := hmass j m
    refine ⟨B, hB, ?_⟩
    intro i t ht
    exact hB_le i t (Ioo_subset_Icc_self (hinner ht))

theorem fwdGalerkinLim_joint_top
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (g_fam (T : Real)) 0 0}
    {V : Nat → Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam) (hτ : 0 < tau)
    (hlim : FwdIsConjGalerkinSubseq (I := I) (M := M)
      g_fam T tau u0 V phi ulim) :
    ∃ tau' : Real, 0 < tau' ∧ tau' ≤ tau ∧
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real) ∞
        (fun q : Real × M =>
          scalarSpecSum (I := I) (M := M) (g_fam (T : Real))
            (fun i t => ulim t i) q.1 q.2)
        (Ioo (0 : Real) tau' ×ˢ (Set.univ : Set M)) := by
  obtain ⟨tau', htau', htau'_tau, hfin⟩ :=
    fwdGalerkinLim_joint_smooth (I := I) (M := M) hG hτ hlim
  refine ⟨tau', htau', htau'_tau, ?_⟩
  rw [contMDiffOn_infty]
  intro N p hp
  let a : Real := p.1 / 2
  let b : Real := (p.1 + tau') / 2
  have ha : 0 < a := by
    dsimp only [a]
    linarith [hp.1.1]
  have hab : a < b := by
    dsimp only [a, b]
    linarith [hp.1.2]
  have hb : b < tau' := by
    dsimp only [b]
    linarith [hp.1.2]
  have hat : a < p.1 := by
    dsimp only [a]
    linarith [hp.1.1]
  have htb : p.1 < b := by
    dsimp only [b]
    linarith [hp.1.2]
  have hpab : p ∈ Icc a b ×ˢ (Set.univ : Set M) :=
    ⟨⟨hat.le, htb.le⟩, Set.mem_univ _⟩
  have hnhds : Icc a b ×ˢ (Set.univ : Set M) ∈ 𝓝 p :=
    prod_mem_nhds (Icc_mem_nhds hat htb) univ_mem
  exact ((hfin ha hab hb N) p hpab).contMDiffAt hnhds |>.contMDiffWithinAt

theorem fwdGalerkinLim_grad_cont
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (g_fam (T : Real)) 0 0}
    {V : Nat → Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (hτ : 0 < tau)
    (hlim : FwdIsConjGalerkinSubseq (I := I) (M := M)
      g_fam T tau u0 V phi ulim) :
    ∃ tau' : Real, 0 < tau' ∧ tau' ≤ tau ∧
      ContinuousOn
        (fun p : Real × M =>
          let g := (reverseFamily (I := I) (M := M)
            (fwdFlow (I := I) g_fam) (T : Real)).metric p.1
          let u := scalarSpecSum (I := I) (M := M)
            (g_fam (T : Real)) (fun k s => ulim s k) p.1
          g.inner p.2 (gradientFun (I := I) g u p.2)
            (gradientFun (I := I) g u p.2))
        (Set.Icc (0 : Real) tau' ×ˢ (Set.univ : Set M)) := by
  classical
  obtain ⟨tauTop, htauTop, htauTop_le, hjoint⟩ :=
    fwdGalerkinLim_joint_top (I := I) (M := M) hG hτ hlim
  let W : Set Real := (fun r : Real => (T : Real) - r) ⁻¹' D.regular
  have hWopen : IsOpen W :=
    D.regular_isOpen.preimage (continuous_const.sub continuous_id)
  have h0W : (0 : Real) ∈ W := by
    change (T : Real) - 0 ∈ D.regular
    simpa only [sub_zero] using T.2
  obtain ⟨l, w, h0lw, hlw⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hWopen.mem_nhds h0W)
  let tauCore : Real := min tauTop (min tau (w / 2))
  have htauCore : 0 < tauCore := by
    dsimp only [tauCore]
    exact lt_min htauTop (lt_min hτ (half_pos h0lw.2))
  have htauCore_top : tauCore ≤ tauTop := by
    exact min_le_left _ _
  have htauCore_tau : tauCore ≤ tau := by
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hmapCore : Set.MapsTo (fun r : Real => (T : Real) - r)
      (Set.Icc (0 : Real) tauCore) D.regular := by
    intro r hr
    apply hlw
    refine ⟨h0lw.1.trans_le hr.1, ?_⟩
    exact lt_of_le_of_lt
      (hr.2.trans ((min_le_right tauTop (min tau (w / 2))).trans
        (min_le_right tau (w / 2))))
      (half_lt_self h0lw.2)
  let tau' : Real := tauCore / 2
  have htau' : 0 < tau' := by
    dsimp only [tau']
    linarith
  have htau'_core : tau' < tauCore := by
    dsimp only [tau']
    linarith
  have htau'_tau : tau' ≤ tau :=
    le_trans htau'_core.le htauCore_tau
  let G := reverseFamily (I := I) (M := M)
    (fwdFlow (I := I) g_fam) (T : Real)
  let f : Real → M → Real := fun t =>
    scalarSpecSum (I := I) (M := M) (g_fam (T : Real))
      (fun k s => ulim s k) t
  have hmapOpen : Set.MapsTo (fun r : Real => (T : Real) - r)
      (Set.Ioo (0 : Real) tauCore) D.regular := by
    intro r hr
    exact hmapCore ⟨hr.1.le, hr.2.le⟩
  have hpos := gradSq_joint (I := I) G.metric isOpen_Ioo
    (rev_gram_smooth (I := I) (M := M) hG (T : Real) hmapOpen)
    f (by
      simpa only [f] using hjoint.mono (Set.prod_mono
        (Set.Ioo_subset_Ioo le_rfl htauCore_top) Set.Subset.rfl))
  refine ⟨tau', htau', htau'_tau, ?_⟩
  rintro ⟨t, x⟩ htx
  by_cases ht0 : t = 0
  · subst t
    have hzero := fwdGalerkinLim_grad_zero (I := I) (M := M)
      hG hτ.le htauCore.le htauCore_tau hmapCore hlim x
    refine hzero.mono ?_
    intro p hp
    exact ⟨⟨hp.1.1, le_trans hp.1.2 htau'_core.le⟩, hp.2⟩
  · have htpos : 0 < t := lt_of_le_of_ne htx.1.1 (Ne.symm ht0)
    have htcore : t < tauCore := lt_of_le_of_lt htx.1.2 htau'_core
    have hopen : (t, x) ∈ Set.Ioo (0 : Real) tauCore ×ˢ
        (Set.univ : Set M) := ⟨⟨htpos, htcore⟩, Set.mem_univ x⟩
    have hnhds : Set.Ioo (0 : Real) tauCore ×ˢ (Set.univ : Set M) ∈
        𝓝 (t, x) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds hopen
    exact ((hpos (t, x) hopen).contMDiffAt hnhds).continuousAt.continuousWithinAt

theorem fwdGalerkinLim_slice_pos
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (g_fam (T : Real)) 0 0}
    {V : Nat → Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam) (hτ : 0 < tau)
    (hlim : FwdIsConjGalerkinSubseq (I := I) (M := M)
      g_fam T tau u0 V phi ulim) :
    ∃ tau' : Real, 0 < tau' ∧ tau' ≤ tau ∧
      ∀ t ∈ Ioo (0 : Real) tau',
        ContMDiff I 𝓘(Real) ∞
          (scalarSpecSum (I := I) (M := M) (g_fam (T : Real))
            (fun i s => ulim s i) t) := by
  obtain ⟨tau', htau', htau'_tau, htop⟩ :=
    fwdGalerkinLim_joint_top (I := I) (M := M) hG hτ hlim
  refine ⟨tau', htau', htau'_tau, ?_⟩
  intro t ht
  have harg : ContMDiffOn I (𝓘(Real, Real).prod I) ∞
      (fun x : M => (t, x)) Set.univ :=
    (contMDiffOn_const (c := t)).prodMk contMDiffOn_id
  have hmaps : Set.MapsTo (fun x : M => (t, x)) Set.univ
      (Ioo (0 : Real) tau' ×ˢ (Set.univ : Set M)) := by
    intro x _hx
    exact ⟨ht, Set.mem_univ x⟩
  exact contMDiffOn_univ.mp (htop.comp harg hmaps)

theorem fwdGalerkinLim_pde
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (g_fam (T : Real)) 0 0}
    {V : Nat → Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam) (hτ : 0 < tau)
    (hlim : FwdIsConjGalerkinSubseq (I := I) (M := M)
      g_fam T tau u0 V phi ulim) :
    ∃ tau' : Real, 0 < tau' ∧ tau' ≤ tau ∧
      ∀ t ∈ Ioo (0 : Real) tau', ∀ x : M,
        HasDerivAt
          (fun s =>
            scalarSpecSum (I := I) (M := M)
              (g_fam (T : Real))
              (fun i r => ulim r i) s x)
          (laplacianAt (I := I) (fwdFlow (I := I) g_fam) ((T : Real) - t)
              (scalarSpecSum (I := I) (M := M)
                (g_fam (T : Real))
                (fun i r => ulim r i) t) x +
            (fwdConjCoeff (I := I) (M := M) ((T : Real) - t) : M → Real) x *
              scalarSpecSum (I := I) (M := M)
                (g_fam (T : Real))
                (fun i r => ulim r i) t x) t := by
  classical
  let q : SmoothRiemannianMetric I M := g_fam (T : Real)
  let hc := tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0
  have htail : EigenvalueTailSummable (I := I) (M := M) q 0 0 :=
    scalar_eigen_tail (I := I) (M := M) q
  obtain ⟨tauJ, htauJ, htauJ_tau, hjet⟩ :=
    fwdGalerkinLim_jet_mass (I := I) (M := M) hG hτ hlim
  obtain ⟨tauD, htauD, _htauD_one, _hreg, hcore⟩ :=
    exists_uniform_lapDiffHs_apply_ccTensorToHs (I := I) (M := M) g_fam hG T
  obtain ⟨tauV, htauV, _htauV_tau, hlift⟩ :=
    fwdGalerkinLimVelocity_lift (I := I) (M := M) hG hτ hlim
  obtain ⟨w, _hwcont, hw0, hwcan⟩ := hlift 0
  let tau' : Real := min tauJ (min tauD tauV)
  have htau' : 0 < tau' := by
    dsimp only [tau']
    exact lt_min htauJ (lt_min htauD htauV)
  have htau'_J : tau' ≤ tauJ := by
    dsimp only [tau']
    exact min_le_left _ _
  have htau'_D : tau' ≤ tauD := by
    dsimp only [tau']
    exact (min_le_right _ _).trans (min_le_left _ _)
  have htau'_V : tau' ≤ tauV := by
    dsimp only [tau']
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨tau', htau', htau'_J.trans htauJ_tau, ?_⟩
  intro t ht x
  have htJ : t < tauJ := ht.2.trans_le htau'_J
  have htDlt : t < tauD := ht.2.trans_le htau'_D
  have htVlt : t < tauV := ht.2.trans_le htau'_V
  have htTauOpen : t ∈ Ioo (0 : Real) tau :=
    ⟨ht.1, htJ.trans_le htauJ_tau⟩
  have htTau : t ∈ Icc (0 : Real) tau :=
    ⟨htTauOpen.1.le, htTauOpen.2.le⟩
  have htD : t ∈ Icc (0 : Real) tauD := ⟨ht.1.le, htDlt.le⟩
  have htV : t ∈ Icc (0 : Real) tauV := ⟨ht.1.le, htVlt.le⟩
  obtain ⟨U, hUall, hscalar⟩ :=
    fwdGalerkinLim_slice_cc (I := I) (M := M) hτ.le hlim htTau
  let f : M → Real :=
    TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) U.toSection
  have hf : ContMDiff I 𝓘(Real, Real) ∞ f := by
    exact TensorRSField.scalar0_smooth (n := (∞ : WithTop ℕ∞)) U.toSection
  have hscalar' :
      scalarSpecSum (I := I) (M := M) q
          (fun i s => ulim s i) t = f := by
    simpa only [q, f] using hscalar
  let h : SmoothRiemannianMetric I M := g_fam ((T : Real) - t)
  let zeta : C^∞⟮I, M; Real⟯ :=
    fwdConjCoeff (I := I) (M := M) ((T : Real) - t)
  let W : SmoothCcTensor q 0 0 :=
    rawTensorConnLapSmooth (I := I) q 0 0 U +
      scalarLapDiffCc (I := I) q h U +
        DifferentialGeometry.Analysis.Parabolic.TensorSpectral.scalarSmul
          (I := I) (M := M) q 0 0 zeta U
  let U3 : TensorHs (I := I) (M := M) q 0 0
      (((1 : Nat) : Real) + 2) :=
    ccTensorToHs (I := I) (M := M) q 0 (((1 : Nat) : Real) + 2) U
  let U1 : TensorHs (I := I) (M := M) q 0 0 ((1 : Nat) : Real) :=
    ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real) U
  let Ubar : TensorHs (I := I) (M := M) q 0 0
      (((1 : Nat) : Real) + 2) :=
    TensorHs.castEquiv (I := I) (M := M)
      (g := q) (r := 0) (s := 0)
      (by norm_num : ((1 + 2 : Nat) : Real) = ((1 : Nat) : Real) + 2)
      (fwdGalerkinLimExt hτ.le hlim (1 + 2) t)
  let U1bar : TensorHs (I := I) (M := M) q 0 0 ((1 : Nat) : Real) :=
    tensorHsInclusion (I := I) (M := M)
      (g := q) (r := 0) (s := 0)
      (by norm_num : ((1 : Nat) : Real) ≤ ((1 : Nat) : Real) + 2) Ubar
  have hUbar : Ubar = U3 := by
    apply TensorHs.ext
    funext i
    simp only [Ubar, TensorHs.castEquiv_coeff]
    have hi := congrArg
      (fun v : TensorHs (I := I) (M := M) q 0 0
          (((1 + 2 : Nat) : Real)) => v.coeff i)
      (hUall (1 + 2))
    simpa only [U3, q, ccTensorToHs_coeff] using hi.symm
  have hU1bar : U1bar = U1 := by
    apply TensorHs.ext
    funext i
    simp only [U1bar, tensorHsInclusion_coeff_apply]
    rw [hUbar]
    simp only [U3, U1, ccTensorToHs_coeff]
  have hlapCore :
      tensorScaleLaplacian (I := I) (M := M)
          (g := q) (r := 0) (s := 0) ((1 : Nat) : Real) U3 =
        ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real)
          (rawTensorConnLapSmooth (I := I) q 0 0 U) := by
    simpa only [U3] using
      tensorScaleLaplacian_apply_ccTensorToHs (I := I) (M := M) q ((1 : Nat) : Real) U
  have hdiffCore :
      lapDiffHs (I := I) (M := M) q h 1 U3 =
        ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real)
          (scalarLapDiffCc (I := I) q h U) := by
    simpa only [q, h, U3] using hcore (1 : Nat) t htD U
  have hpotCore :
      scalarPotHs (I := I) (M := M) q zeta 1 U1 =
        ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real)
          (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.scalarSmul
            (I := I) (M := M) q 0 0 zeta U) := by
    simpa only [U1] using
      scalarPotHs_apply_ccTensorToHs (I := I) (M := M) q zeta 1 U
  have hvelExpand :
      fwdGalerkinLimVelocityHs hτ.le hlim 1 t =
        tensorScaleLaplacian (I := I) (M := M)
            (g := q) (r := 0) (s := 0) ((1 : Nat) : Real) Ubar +
          lapDiffHs (I := I) (M := M) q h 1 Ubar +
          scalarPotHs (I := I) (M := M) q zeta 1 U1bar := by
    rfl
  have hW1 :
      ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real) W =
        fwdGalerkinLimVelocityHs hτ.le hlim 1 t := by
    calc
      _ = ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real)
              (rawTensorConnLapSmooth (I := I) q 0 0 U) +
            ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real)
              (scalarLapDiffCc (I := I) q h U) +
            ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real)
              (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.scalarSmul
                (I := I) (M := M) q 0 0 zeta U) := by
              simp only [W, ccTensorToHs_add]
      _ = tensorScaleLaplacian (I := I) (M := M)
              (g := q) (r := 0) (s := 0) ((1 : Nat) : Real) U3 +
            lapDiffHs (I := I) (M := M) q h 1 U3 +
            scalarPotHs (I := I) (M := M) q zeta 1 U1 := by
              rw [← hlapCore, ← hdiffCore, ← hpotCore]
      _ = _ := by
        rw [← hUbar, ← hU1bar]
        exact hvelExpand.symm
  let J10 := tensorHsInclusion (I := I) (M := M)
    (g := q) (r := 0) (s := 0)
    (by norm_num : ((0 : Nat) : Real) ≤ ((1 : Nat) : Real))
  have hcan :
      J10 (ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real) W) =
        fwdGalerkinLimVelocityCan hτ.le hlim 0 t := by
    have hz := congrArg J10 hW1
    simpa only [J10, fwdGalerkinLimVelocityCan, q] using hz
  let tt : Icc (0 : Real) tauV := ⟨t, htV⟩
  have hWcoeff (i : Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) q 0 0) :
      tensorL2Coeff (I := I) (M := M) hc
          (SmoothCcTensor.toL2 W) i =
        (fwdGalerkinLimVelocity hτ.le hlim t).coeff i := by
    have h1 := congrArg
      (fun z : TensorHs (I := I) (M := M) q 0 0 ((0 : Nat) : Real) =>
        z.coeff i) hcan
    have h2 := congrArg
      (fun z : TensorHs (I := I) (M := M) q 0 0 ((0 : Nat) : Real) =>
        z.coeff i) (hwcan tt)
    have h3 := congrArg
      (fun z : TensorHs (I := I) (M := M) q 0 0 (0 : Real) =>
        z.coeff i) (hw0 tt)
    calc
      _ = (ccTensorToHs (I := I) (M := M) q 0
          ((1 : Nat) : Real) W).coeff i := by
        simpa only [hc] using
          (ccTensorToHs_coeff (I := I) (M := M) q 0
            ((1 : Nat) : Real) W i).symm
      _ = (fwdGalerkinLimVelocityCan hτ.le hlim 0 t).coeff i := by
        simpa only [J10, tensorHsInclusion_coeff_apply] using h1
      _ = (w tt).coeff i := by
        simpa only [tt] using h2.symm
      _ = (fwdGalerkinLimVelocity hτ.le hlim t).coeff i := by
        simpa only [tt, tensorHsInclusion_coeff_apply] using h3
  let a : Real := t / 2
  let b : Real := (t + tauJ) / 2
  have ha : 0 < a := by
    exact half_pos ht.1
  have hab : a < b := by
    dsimp only [a, b]
    linarith only [htauJ]
  have hb : b < tauJ := by
    dsimp only [b]
    linarith only [htJ]
  obtain ⟨_hcoeff, hmass⟩ := hjet ha hab.le hb
  have hIcc : Icc a b ⊆ Ioo (0 : Real) tau := by
    intro s hs
    constructor
    · exact ha.trans_le hs.1
    · exact hs.2.trans_lt (hb.trans_le htauJ_tau)
  have htIcc : t ∈ Icc a b := by
    constructor <;> dsimp only [a, b] <;> linarith only [ht.1, htJ]
  have hat : a < t := by
    exact half_lt_self ht.1
  have htb : t < b := by
    dsimp only [b]
    linarith only [htJ]
  have hmass1 : ∀ j : Nat, j ≤ 1 → ∀ m : Nat,
      ∃ B : Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) q 0 0 → Real,
        Summable B ∧
        ∀ i s, s ∈ Icc a b →
          tensorSobolevWeight (I := I) (M := M) i (m : Real) *
            (iteratedDeriv j (fun r => ulim r i) s) ^ 2 ≤ B i := by
    intro j _hj m
    simpa only [q] using hmass j m
  have hderiv :
      HasDerivAt
        (fun s => scalarSpecSum (I := I) (M := M) q
          (fun i r => ulim r i) s x)
        (scalarSpecSum (I := I) (M := M) q
          (fun i s => deriv (fun r => ulim r i) s) t x) t := by
    exact (scalarSpec_d1 (I := I) (M := M) q htail hab
      (fun i r => ulim r i) isOpen_Ioo hIcc
      (fun i => fwdGalerkinLim_mode_c1 hτ hlim i) hmass1 x htIcc).hasDerivAt
        (Icc_mem_nhds hat htb)
  have hderivSeries :
      scalarSpecSum (I := I) (M := M) q
          (fun i s => deriv (fun r => ulim r i) s) t x =
        scalarSpecSum (I := I) (M := M) q
          (fun i _ => (fwdGalerkinLimVelocity hτ.le hlim t).coeff i) t x := by
    unfold scalarSpecSum
    apply tsum_congr
    intro i
    change deriv (fun r => ulim r i) t * _ =
      (fwdGalerkinLimVelocity hτ.le hlim t).coeff i * _
    rw [(fwdGalerkinLim_mode_deriv hτ hlim htTauOpen i).deriv]
  have hseriesW :
      scalarSpecSum (I := I) (M := M) q
          (fun i _ => (fwdGalerkinLimVelocity hτ.le hlim t).coeff i) t x =
        TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) W.toSection x := by
    calc
      _ = scalarSpecSum (I := I) (M := M) q
          (fun i _ => tensorL2Coeff (I := I) (M := M) hc
            (SmoothCcTensor.toL2 W) i) 0 x := by
              unfold scalarSpecSum
              apply tsum_congr
              intro i
              change (fwdGalerkinLimVelocity hτ.le hlim t).coeff i * _ =
                tensorL2Coeff (I := I) (M := M) hc
                  (SmoothCcTensor.toL2 W) i * _
              rw [hWcoeff i]
      _ = _ := congrFun (scalarSpec_cc (I := I) (M := M) q W) x
  have htime :
      HasDerivAt
        (fun s => scalarSpecSum (I := I) (M := M) q
          (fun i r => ulim r i) s x)
        (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) W.toSection x) t :=
    hderiv.congr_deriv (hderivSeries.trans hseriesW)
  have hWscalar :
      TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) W.toSection x =
        ΔG (I := I) h ⟨_, hf⟩ x + (zeta : M → Real) x * f x := by
    simp only [W, SmoothCcTensor.toSection_add, TensorRSField.scalar0_add,
      Pi.add_apply, rawLap_cc_scalar (I := I) (M := M) q U x,
      scalarLapDiff_eq (I := I) (M := M) q h U x,
      DifferentialGeometry.Analysis.Sobolev.scalar0_smul_cc
        (I := I) (M := M) q zeta U x, f]
    rw [← add_sub_assoc, add_sub_cancel_left]
  have hlap :
      laplacianAt (I := I) (fwdFlow (I := I) g_fam) ((T : Real) - t) f x =
        ΔG (I := I) h ⟨_, hf⟩ x := by
    with_unfolding_all
      simpa only [h, fwdFlow] using
        (laplacianAt_eq_delta (I := I) (M := M)
          (fwdFlow (I := I) g_fam) ((T : Real) - t) hf (by rfl) x)
  refine htime.congr_deriv ?_
  rw [hscalar']
  rw [hlap]
  simpa only [zeta] using hWscalar

theorem fwd_heatpot_of_gallim
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (g_fam (T : Real)) 0 0}
    {V : Nat → Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam) (hτ : 0 < tau)
    (hlim : FwdIsConjGalerkinSubseq (I := I) (M := M)
      g_fam T tau u0 V phi ulim) :
    ∃ tau' : Real, ∃ htau' : 0 < tau', tau' ≤ tau ∧
      DifferentialGeometry.Analysis.Parabolic.IsHeatOn
        (RealTimeInterval.closed 0 tau' htau'.le)
        (reverseFamily (I := I) (M := M) (fwdFlow (I := I) g_fam) (T : Real))
        (fun s x =>
          scalarSpecSum (I := I) (M := M) (g_fam (T : Real))
            (fun i r => ulim r i) s x) := by
  obtain ⟨tauP, htauP, htauP_tau, hpde⟩ :=
    fwdGalerkinLim_pde (I := I) (M := M) hG hτ hlim
  obtain ⟨tauS, htauS, _htauS_tau, hsmooth⟩ :=
    fwdGalerkinLim_joint_top (I := I) (M := M) hG hτ hlim
  obtain ⟨tauL, htauL, _htauL_tau, hslice⟩ :=
    fwdGalerkinLim_slice_pos (I := I) (M := M) hG hτ hlim
  have hcont := fwdGalerkinLim_joint_cont (I := I) (M := M) hτ hlim
  let rho : Real := min tauP (min tauS tauL)
  have hrho : 0 < rho := by
    dsimp only [rho]
    exact lt_min htauP (lt_min htauS htauL)
  have hrhoP : rho ≤ tauP := by
    dsimp only [rho]
    exact min_le_left _ _
  have hrhoS : rho ≤ tauS := by
    dsimp only [rho]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hrhoL : rho ≤ tauL := by
    dsimp only [rho]
    exact (min_le_right _ _).trans (min_le_right _ _)
  let tau' : Real := rho / 2
  have htau' : 0 < tau' := by
    dsimp only [tau']
    positivity
  have htau'P : tau' < tauP := by
    dsimp only [tau']
    exact (half_lt_self hrho).trans_le hrhoP
  have htau'S : tau' < tauS := by
    dsimp only [tau']
    exact (half_lt_self hrho).trans_le hrhoS
  have htau'L : tau' < tauL := by
    dsimp only [tau']
    exact (half_lt_self hrho).trans_le hrhoL
  have htau'_tau : tau' ≤ tau :=
    (htau'P.trans_le htauP_tau).le
  refine ⟨tau', htau', htau'_tau, ?_⟩
  refine
    { jointSmooth := ?_
      jointCont := ?_
      sliceSmooth := ?_
      equation := ?_ }
  · exact hsmooth.mono (by
      rintro ⟨s, x⟩ ⟨hs, hx⟩
      exact ⟨⟨hs.1, hs.2.trans htau'S⟩, hx⟩)
  · exact hcont.mono (by
      rintro ⟨s, x⟩ ⟨hs, hx⟩
      exact ⟨⟨hs.1, hs.2.trans htau'_tau⟩, hx⟩)
  · intro s hs
    change s ∈ Icc (0 : Real) tau' at hs
    by_cases hs0 : s = 0
    · subst s
      rw [fwdGalerkinLim_initial (I := I) (M := M) hlim]
      exact TensorRSField.scalar0_smooth
        (n := (∞ : WithTop ℕ∞)) u0.toSection
    · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      exact hslice s ⟨hspos, hs.2.trans_lt htau'L⟩
  · intro s hs x
    change s ∈ Ioo (0 : Real) tau' at hs
    have hsP : s ∈ Ioo (0 : Real) tauP :=
      ⟨hs.1, hs.2.trans htau'P⟩
    with_unfolding_all
      simpa only [laplacianAt, reverseFamily, fwdFlow, fwdConjCoeff_apply, mul_zero, add_zero]
        using hpde s hsP x

omit [SigmaCompactSpace M] in
theorem fwd_exists_heat_solution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam) (T : D.RegularTime)
    (u0 : SmoothCcTensor (g_fam (T : Real)) 0 0) :
    ∃ tau' : Real, ∃ htau' : 0 < tau', tau' ≤ 1 ∧
      ∃ u : Real → M → Real,
        DifferentialGeometry.Analysis.Parabolic.IsHeatOn
          (RealTimeInterval.closed 0 tau' htau'.le)
          (reverseFamily (I := I) (M := M) (fwdFlow (I := I) g_fam) (T : Real)) u ∧
        u 0 = TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) u0.toSection := by
  obtain ⟨tau, htau, htau_one, hsubseq⟩ :=
    fwd_scalar_galerkin_subseq (I := I) (M := M) g_fam hG T
  obtain ⟨V, phi, ulim, hlim⟩ := hsubseq u0
  obtain ⟨tau', htau', htau'_tau, hpot⟩ :=
    fwd_heatpot_of_gallim (I := I) (M := M) hG htau hlim
  let u : Real → M → Real := fun s x =>
    scalarSpecSum (I := I) (M := M) (g_fam (T : Real))
      (fun i r => ulim r i) s x
  refine ⟨tau', htau', htau'_tau.trans htau_one, u, ?_, ?_⟩
  · simpa only [u] using hpot
  · simpa only [u] using fwdGalerkinLim_initial (I := I) (M := M) hlim

/-! ## Finite-Span Uniform Bounds and Global Forward-Heat Existence -/

open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

/-- Uniform critical Garding bound across all starting times in a compact regular interval
`[a, b] ⊆ D.regular`, for the forward heat equation (`fwdConjCoeff = 0`). -/
theorem fwd_scalar_crit_span
    {D : RealTimeInterval} (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    {a b : Real} (hab : Set.Icc a b ⊆ D.regular) :
    ∃ ρ : Real, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (T : D.RegularTime), (T : Real) ∈ Set.Icc a b →
        ∀ h : Real, 0 < h → h ≤ ρ → a ≤ (T : Real) - h →
          (∀ s ∈ Set.Icc (0 : Real) h, (T : Real) - s ∈ D.regular) ∧
          ∃ Cmid : ℕ → Real, (∀ n, 0 ≤ Cmid n) ∧
            ∀ (n : ℕ) s, s ∈ Set.Icc (0 : Real) h →
              ∀ (F : Finset
                  (Analysis.Parabolic.TensorSpectral.TensorEigenIdx
                    (I := I) (M := M) (g_fam (T : Real)) 0 0))
                (v : TensorHs (I := I) (M := M)
                  (g_fam (T : Real)) 0 0 0)
                (hv : (Function.support v.coeff).Finite),
                hv.toFinset ⊆ F →
                  2 * ∑ i ∈ F,
                      tensorSobolevWeight (I := I) (M := M) i (n : Real) *
                        (v.coeff i *
                          tensorL2Coeff (I := I) (M := M)
                            (tensorResolventL2_isCompactOperator
                              (I := I) (M := M)
                              (g_fam (T : Real)) 0 0)
                            (SmoothCcTensor.toL2
                              (scalarLapDiffCc (I := I)
                                  (g_fam (T : Real))
                                  (g_fam ((T : Real) - s))
                                  (tensorHsSmoothRepr (I := I) (M := M) v hv) +
                                DifferentialGeometry.Analysis.Parabolic.TensorSpectral.scalarSmul
                                  (I := I) (M := M) (g_fam (T : Real)) 0 0
                                  (fwdConjCoeff (I := I) (M := M) ((T : Real) - s))
                                  (tensorHsSmoothRepr (I := I) (M := M) v hv))) i) ≤
                    ((23 : Real) / 12) *
                        (∑ i ∈ F,
                          tensorSobolevWeight (I := I) (M := M) i
                              ((n + 1 : ℕ) : Real) * (v.coeff i) ^ 2) +
                      Cmid n *
                        (∑ i ∈ F,
                          tensorSobolevWeight (I := I) (M := M) i (n : Real) *
                            (v.coeff i) ^ 2) := by
  classical
  obtain ⟨ρ, hρ, hρone, hA2span⟩ :=
    cc_a2_span (I := I) (M := M) g_fam hG hab
  refine ⟨ρ, hρ, hρone, ?_⟩
  intro T hT h hh hhρ hleft
  obtain ⟨hreg, hA2⟩ := hA2span T hT h hh hhρ hleft
  choose C2 hC2_nn hC2 using hA2
  refine ⟨hreg, C2, hC2_nn, ?_⟩
  intro n s hs F v hv hsub
  let U : SmoothCcTensor (g_fam (T : Real)) 0 0 :=
    tensorHsSmoothRepr (I := I) (M := M) v hv
  let A2 : SmoothCcTensor (g_fam (T : Real)) 0 0 :=
    scalarLapDiffCc (I := I) (g_fam (T : Real)) (g_fam ((T : Real) - s)) U
  let L2 : Real :=
    ∑ i ∈ F, tensorSobolevWeight (I := I) (M := M) i (n : Real) *
      (v.coeff i * tensorL2Coeff (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) (g_fam (T : Real)) 0 0)
        (SmoothCcTensor.toL2 A2) i)
  let Ehi : Real :=
    ∑ i ∈ F, tensorSobolevWeight (I := I) (M := M) i ((n + 1 : ℕ) : Real) * (v.coeff i) ^ 2
  let Elo : Real :=
    ∑ i ∈ F, tensorSobolevWeight (I := I) (M := M) i (n : Real) * (v.coeff i) ^ 2
  have h2 : 2 * L2 ≤ ((5 : Real) / 3) * Ehi + C2 n * Elo := by
    simpa only [L2, Ehi, Elo, A2, U] using hC2 n s hs F v hv hsub
  have hEhi_nonneg : 0 ≤ Ehi :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (tensorSobolevWeight_nonneg (I := I) (M := M) i _) (sq_nonneg _)
  have hmono : ((5 : Real) / 3) * Ehi ≤ ((23 : Real) / 12) * Ehi :=
    mul_le_mul_of_nonneg_right (by norm_num) hEhi_nonneg
  have hfinal : 2 * L2 ≤ ((23 : Real) / 12) * Ehi + C2 n * Elo := by linarith
  have hzero :
      DifferentialGeometry.Analysis.Parabolic.TensorSpectral.scalarSmul
        (I := I) (M := M) (g_fam (T : Real)) 0 0
        (fwdConjCoeff (I := I) (M := M) ((T : Real) - s)) U = 0 := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    change (fwdConjCoeff (I := I) (M := M) ((T : Real) - s) : M → Real) x •
      U.toSection x = 0
    rw [fwdConjCoeff_apply, zero_smul]
  rw [hzero, add_zero]
  simpa only [L2, Ehi, Elo, A2, U] using hfinal

/-- Uniform Galerkin subsequence extraction across all base times `T ∈ [a, b]`. -/
theorem fwd_galerkin_span
    {D : RealTimeInterval} (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    {a b : Real} (hab : Set.Icc a b ⊆ D.regular) :
    ∃ ρ : Real, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (T : D.RegularTime), (T : Real) ∈ Set.Icc a b →
        ∀ h : Real, ∀ _hh : 0 < h, h ≤ ρ → a ≤ (T : Real) - h →
          (∀ s ∈ Set.Icc (0 : Real) h, (T : Real) - s ∈ D.regular) ∧
          ∀ u0 : SmoothCcTensor (g_fam (T : Real)) 0 0,
            ∃ V : Nat → Real →
                Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
                  (g_fam (T : Real)) 0 0 → Real,
            ∃ phi : Nat → Nat,
            ∃ ulim : Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
                (g_fam (T : Real)) 0 0 → Real,
              FwdIsConjGalerkinSubseq (I := I) (M := M) g_fam T h u0 V phi ulim := by
  classical
  obtain ⟨ρ2, hρ2, hρ2one, hA2⟩ :=
    lapDiff_short_time_uniform_bound_core_apply (I := I) (M := M) g_fam hG hab
  obtain ⟨ρc, hρc, _hρcone, hcritSpan⟩ :=
    fwd_scalar_crit_span (I := I) (M := M) g_fam hG hab
  let ρ : Real := min ρ2 ρc
  have hρ : 0 < ρ := lt_min hρ2 hρc
  have hρone : ρ ≤ 1 := (min_le_left ρ2 ρc).trans hρ2one
  refine ⟨ρ, hρ, hρone, ?_⟩
  intro T hT h hh hhρ hleft
  have hh2 : h ≤ ρ2 := hhρ.trans (min_le_left ρ2 ρc)
  have hhc : h ≤ ρc := hhρ.trans (min_le_right ρ2 ρc)
  obtain ⟨hreg, hcont2, _C2, _hbound2, hcore⟩ := hA2 T hT h hh hh2 hleft
  obtain ⟨_hreg', Cmid, hCmid, hcrit⟩ := hcritSpan T hT h hh hhc hleft
  have hpert : ContinuousOn
      (fun s : Real ↦ fwdScalarGalerkinPert (I := I) (M := M) g_fam T s)
      (Set.Icc 0 h) := by
    simpa only [fwdScalarGalerkinPert] using hcont2
  have hGtime : FwdIsGalerkinTime (I := I) (M := M) g_fam T ⟨h⟩ :=
    fwd_exists_galerkin_solution_on (I := I) (M := M) g_fam T hh (hhρ.trans hρone) hpert
  have hbound := fwd_galerkin_bound_on (I := I) (M := M) g_fam T hGtime Cmid hCmid hcrit hcore
  have hsub := fwd_galerkin_subseq_on (I := I) (M := M) g_fam T hh hbound hpert
  exact ⟨hreg, hsub⟩

private theorem norm_velocity_sum_le
    {F : Type*} [SeminormedAddCommGroup F]
    (x y z : F) {c₂ c₁ r : Real}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ c₂ * r) (hz : ‖z‖ ≤ c₁ * r) :
    ‖x + y + z‖ ≤ (1 + c₂ + c₁) * r := by
  calc
    _ ≤ (‖x‖ + ‖y‖) + ‖z‖ :=
      (norm_add_le (x + y) z).trans (add_le_add (norm_add_le x y) le_rfl)
    _ ≤ (r + c₂ * r) + c₁ * r := add_le_add (add_le_add hx hy) hz
    _ = (1 + c₂ + c₁) * r := by rw [add_mul, add_mul, one_mul]

/-- Sobolev-scale lifting of the Galerkin velocity on an arbitrary interval `[0, tau]`
satisfying `hreg` and `hcore`. -/
theorem fwdGalerkinVelocity_lift_on
    {D : RealTimeInterval}
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (g_fam (T : Real)) 0 0}
    {V : Nat → Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam) (hτ : 0 < tau)
    (hlim : FwdIsConjGalerkinSubseq (I := I) (M := M) g_fam T tau u0 V phi ulim)
    (hreg : ∀ s ∈ Icc (0 : Real) tau, (T : Real) - s ∈ D.regular)
    (hcore : ∀ s ∈ Icc (0 : Real) tau,
      ∀ v : ScalarH2Core (I := I) (M := M) (g_fam (T : Real)),
        tensorHsZeroEquivL2 (I := I) (M := M)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) (g_fam (T : Real)) 0 0)
            (lapDiff (I := I) (M := M) g_fam T s v.1) =
          lapDiffCore (I := I) (M := M) (g_fam (T : Real))
            (g_fam ((T : Real) - s)) v) :
    ∀ m : Nat, ∃ w : Icc (0 : Real) tau →
        TensorHs (I := I) (M := M) (g_fam (T : Real)) 0 0 (m : Real),
      Continuous w ∧
        (∀ t, tensorHsInclusion (I := I) (M := M)
            (g := g_fam (T : Real)) (r := 0) (s := 0)
            (by positivity : (0 : Real) ≤ (m : Real)) (w t) =
          fwdGalerkinLimVelocity hτ.le hlim (t : Real)) ∧
        ∀ t, w t = fwdGalerkinLimVelocityCan hτ.le hlim m (t : Real) := by
  classical
  have hnorm :=
    DifferentialGeometry.Analysis.Elliptic.exists_bound_norm_lapDiffHs_on_Icc
      (I := I) (M := M) g_fam hG T hreg
  have hEq := lapDiffHs_apply_eq_lapDiff (I := I) (M := M) g_fam T hcore
  let q : SmoothRiemannianMetric I M := g_fam (T : Real)
  let K : Set Real := Icc (0 : Real) tau
  let R : Set Real := {s : Real | (T : Real) - s ∈ D.regular}
  let zeta : Real → C^∞⟮I, M; Real⟯ := fun s => fwdConjCoeff (I := I) (M := M) s
  have hK : IsCompact K := isCompact_Icc
  have hKR : K ⊆ R := fun s hs => hreg s hs
  have hzeta : ContMDiffOn (I.prod (modelWithCornersSelf Real Real))
      (modelWithCornersSelf Real Real) ∞
      (fun p : M × Real => (zeta p.2 : M → Real) p.1)
      ((Set.univ : Set M) ×ˢ R) := by
    simpa only [zeta, fwdConjCoeff_apply] using
      (contMDiff_const : ContMDiff (I.prod (modelWithCornersSelf Real Real))
        (modelWithCornersSelf Real Real) ∞ (fun _ : M × Real => (0 : Real))).contMDiffOn
  intro m
  obtain ⟨B, hB⟩ := hlim.lim_mass (m + 1 + 2)
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := hnorm (m + 1)
  obtain ⟨C₁, hC₁_nn, hC₁⟩ :=
    scalarPotHs_uniform (I := I) (M := M) q zeta (K := K) (S := R) hK hKR hzeta (m + 1)
  have hfac : 0 ≤ 1 + C₂ + C₁ := by positivity
  let C : Real := (1 + C₂ + C₁) * Real.sqrt B
  have hC_nn : 0 ≤ C := mul_nonneg hfac (Real.sqrt_nonneg B)
  let W : Icc (0 : Real) tau →
      TensorHs (I := I) (M := M) q 0 0 ((m + 1 : Nat) : Real) :=
    fun t => fwdGalerkinLimVelocityHs hτ.le hlim (m + 1) t
  have hW_bound (t : Icc (0 : Real) tau) : ‖W t‖ ≤ C := by
    have hExtSq : ‖fwdGalerkinLimExt hτ.le hlim (m + 1 + 2) t‖ ^ 2 ≤ B := by
      rw [fwdGalerkinLimExt_mem hτ.le hlim (m + 1 + 2) t.2, TensorHs.norm_sq_eq_tsum]
      simpa only [fwdGalerkinLimHs] using (hB t t.2).2
    exact fwdGalerkinLimVelocity_lift_norm hτ.le hlim m t hC₂_nn hC₁_nn
      hExtSq (hC₂ t t.2) (hC₁ t t.2)
  have hW0 (t : Icc (0 : Real) tau) :
      tensorHsInclusion (I := I) (M := M)
          (g := q) (r := 0) (s := 0)
          (by positivity : (0 : Real) ≤ ((m + 1 : Nat) : Real)) (W t) =
        fwdGalerkinLimVelocity hτ.le hlim (t : Real) := by
    exact fwdGalerkinLimVelocity_lift_project hτ.le hlim m t t.2
      (lapHs_inc (I := I) (M := M) q (g_fam ((T : Real) - t)) (Nat.zero_le (m + 1)))
      (hEq t t.2)
  have hm : (m : Real) < ((m + 1 : Nat) : Real) := by
    exact_mod_cast Nat.lt_succ_self m
  have hvelCoeffOn
      (i : Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) q 0 0) :
      ContinuousOn
        (fun s : Real => (fwdGalerkinLimVelocity hτ.le hlim s).coeff i)
        (Icc (0 : Real) tau) :=
    (coeffCLM (I := I) (M := M) (g := q) (r := 0) (s := 0)
      (σ := 0) i).continuous.comp_continuousOn
        (fwdGalerkinLimVelocity_cont hτ.le hlim)
  have hvelCoeff
      (i : Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) q 0 0) :
      Continuous (fun t : Icc (0 : Real) tau =>
        (fwdGalerkinLimVelocity hτ.le hlim (t : Real)).coeff i) :=
    (hvelCoeffOn i).domRestrict
  have hcoeff
      (i : Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) q 0 0) :
      Continuous (fun t : Icc (0 : Real) tau => (W t).coeff i) := by
    refine (hvelCoeff i).congr ?_
    intro t
    have hi := congrArg
      (fun v : TensorHs (I := I) (M := M) q 0 0 0 => v.coeff i) (hW0 t)
    simpa only [tensorHsInclusion_coeff_apply] using hi.symm
  have hdown := cont_of_coeff (I := I) (M := M) hm W hC_nn hW_bound hcoeff
  let w : Icc (0 : Real) tau → TensorHs (I := I) (M := M) q 0 0 (m : Real) :=
    fun t => tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 0) hm.le (W t)
  refine ⟨w, hdown, ?_, ?_⟩
  · intro t
    apply TensorHs.ext; funext i
    have hi := congrArg
      (fun v : TensorHs (I := I) (M := M) q 0 0 0 => v.coeff i) (hW0 t)
    simpa only [w, tensorHsInclusion_coeff_apply] using hi
  · intro t; rfl

theorem fwdGalerkinExt_deriv_on
    {D : RealTimeInterval}
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (g_fam (T : Real)) 0 0}
    {V : Nat → Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam) (hτ : 0 < tau)
    (hlim : FwdIsConjGalerkinSubseq (I := I) (M := M) g_fam T tau u0 V phi ulim)
    (hreg : ∀ s ∈ Icc (0 : Real) tau, (T : Real) - s ∈ D.regular)
    (hcore : ∀ s ∈ Icc (0 : Real) tau,
      ∀ v : ScalarH2Core (I := I) (M := M) (g_fam (T : Real)),
        tensorHsZeroEquivL2 (I := I) (M := M)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) (g_fam (T : Real)) 0 0)
            (lapDiff (I := I) (M := M) g_fam T s v.1) =
          lapDiffCore (I := I) (M := M) (g_fam (T : Real))
            (g_fam ((T : Real) - s)) v) :
    ∀ m : Nat, ∃ w : Real →
        TensorHs (I := I) (M := M) (g_fam (T : Real)) 0 0 (m : Real),
      Continuous w ∧
        (∀ t ∈ Icc (0 : Real) tau,
          tensorHsInclusion (I := I) (M := M)
              (g := g_fam (T : Real)) (r := 0) (s := 0)
              (by positivity : (0 : Real) ≤ (m : Real)) (w t) =
            fwdGalerkinLimVelocity hτ.le hlim t) ∧
        (∀ t ∈ Icc (0 : Real) tau,
          w t = fwdGalerkinLimVelocityCan hτ.le hlim m t) ∧
        ∀ t ∈ Ioo (0 : Real) tau,
          HasDerivAt (fwdGalerkinLimExt hτ.le hlim m) (w t) t := by
  classical
  have hlift := fwdGalerkinVelocity_lift_on (I := I) (M := M) hG hτ hlim hreg hcore
  intro m
  obtain ⟨w₀, hw₀, hw₀_eq, hw₀_can⟩ := hlift m
  let w : Real → TensorHs (I := I) (M := M) (g_fam (T : Real)) 0 0 (m : Real) :=
    Set.IccExtend hτ.le w₀
  have hw : Continuous w := by simpa only [w] using Continuous.Icc_extend' hw₀
  have hw_mem (t : Real) (ht : t ∈ Icc (0 : Real) tau) : w t = w₀ ⟨t, ht⟩ := by
    simpa only [w] using Set.IccExtend_of_mem hτ.le w₀ ht
  have hw_eq (t : Real) (ht : t ∈ Icc (0 : Real) tau) :
      tensorHsInclusion (I := I) (M := M)
          (g := g_fam (T : Real)) (r := 0) (s := 0)
          (by positivity : (0 : Real) ≤ (m : Real)) (w t) =
        fwdGalerkinLimVelocity hτ.le hlim t := by
    rw [hw_mem t ht]; exact hw₀_eq ⟨t, ht⟩
  have hw_can (t : Real) (ht : t ∈ Icc (0 : Real) tau) :
      w t = fwdGalerkinLimVelocityCan hτ.le hlim m t := by
    rw [hw_mem t ht]; exact hw₀_can ⟨t, ht⟩
  refine ⟨w, hw, hw_eq, hw_can, ?_⟩
  have h0 : (0 : Real) ∈ Icc (0 : Real) tau := ⟨le_rfl, hτ.le⟩
  have hftc (r : Real) (hr : r ∈ Icc (0 : Real) tau) :
      fwdGalerkinLimExt hτ.le hlim m r =
        fwdGalerkinLimExt hτ.le hlim m 0 + ∫ s in (0 : Real)..r, w s := by
    apply TensorHs.ext; funext i
    have hInt : IntervalIntegrable w volume 0 r := hw.intervalIntegrable _ _
    have hmap := ContinuousLinearMap.intervalIntegral_comp_comm
      (coeffCLM (I := I) (M := M) (g := g_fam (T : Real)) (r := 0) (s := 0)
        (σ := (m : Real)) i) hInt
    change (∫ s in (0 : Real)..r, (w s).coeff i) =
      (∫ s in (0 : Real)..r, w s).coeff i at hmap
    have hIntEq :
        (∫ s in (0 : Real)..r, (w s).coeff i) =
          ∫ s in (0 : Real)..r, (fwdGalerkinLimVelocity hτ.le hlim s).coeff i := by
      refine intervalIntegral.integral_congr (fun s hs => ?_)
      have hsI : s ∈ Icc (0 : Real) tau := (uIcc_subset_Icc h0 hr) hs
      have hi := congrArg
        (fun v : TensorHs (I := I) (M := M) (g_fam (T : Real)) 0 0 0 => v.coeff i)
        (hw_eq s hsI)
      simpa only [tensorHsInclusion_coeff_apply] using hi
    simp only [fwdGalerkinLimExt_mem hτ.le hlim m hr,
      fwdGalerkinLimExt_mem hτ.le hlim m h0, fwdGalerkinLimHs, TensorHs.add_coeff]
    rw [fwdGalerkinLim_mode_ftc hτ hlim r hr i, hlim.lim_initial i, ← hmap, hIntEq]
  intro t ht
  have hwIoo : ContinuousOn w (Ioo (0 : Real) tau) := hw.continuousOn
  have hwAt : ContinuousAt w t := hw.continuousAt
  have hwInt : IntervalIntegrable w volume 0 t := hw.intervalIntegrable _ _
  have hwMeas : StronglyMeasurableAtFilter w (nhds t) volume :=
    hwIoo.stronglyMeasurableAtFilter isOpen_Ioo t ht
  have hprim : HasDerivAt (fun r : Real => ∫ s in (0 : Real)..r, w s) (w t) t :=
    intervalIntegral.integral_hasDerivAt_right hwInt hwMeas hwAt
  have hsum : HasDerivAt
      (fun r : Real => fwdGalerkinLimExt hτ.le hlim m 0 + ∫ s in (0 : Real)..r, w s)
      (w t) t :=
    hprim.const_add (fwdGalerkinLimExt hτ.le hlim m 0)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
  exact hftc r hr

theorem fwdGalerkinExt_ode_on
    {D : RealTimeInterval}
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (g_fam (T : Real)) 0 0}
    {V : Nat → Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam) (hτ : 0 < tau)
    (hlim : FwdIsConjGalerkinSubseq (I := I) (M := M) g_fam T tau u0 V phi ulim)
    (hreg : ∀ s ∈ Icc (0 : Real) tau, (T : Real) - s ∈ D.regular)
    (hcore : ∀ s ∈ Icc (0 : Real) tau,
      ∀ v : ScalarH2Core (I := I) (M := M) (g_fam (T : Real)),
        tensorHsZeroEquivL2 (I := I) (M := M)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) (g_fam (T : Real)) 0 0)
            (lapDiff (I := I) (M := M) g_fam T s v.1) =
          lapDiffCore (I := I) (M := M) (g_fam (T : Real))
            (g_fam ((T : Real) - s)) v) :
    ∀ m : Nat, ∀ t ∈ Ioo (0 : Real) tau,
      HasDerivAt (fwdGalerkinLimExt hτ.le hlim m)
        (fwdGalerkinLimVelocityCan hτ.le hlim m t) t := by
  have hd := fwdGalerkinExt_deriv_on (I := I) (M := M) hG hτ hlim hreg hcore
  intro m t ht
  obtain ⟨w, _hw, _hw0, hwCan, hwDeriv⟩ := hd m
  have h := hwDeriv t ht
  rw [hwCan t ⟨ht.1.le, ht.2.le⟩] at h
  exact h

theorem fwdGalerkinExt_smooth_on
    {D : RealTimeInterval}
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (g_fam (T : Real)) 0 0}
    {V : Nat → Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam) (hτ : 0 < tau)
    (hlim : FwdIsConjGalerkinSubseq (I := I) (M := M) g_fam T tau u0 V phi ulim)
    (hreg : ∀ s ∈ Icc (0 : Real) tau, (T : Real) - s ∈ D.regular)
    (hcore : ∀ s ∈ Icc (0 : Real) tau,
      ∀ v : ScalarH2Core (I := I) (M := M) (g_fam (T : Real)),
        tensorHsZeroEquivL2 (I := I) (M := M)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) (g_fam (T : Real)) 0 0)
            (lapDiff (I := I) (M := M) g_fam T s v.1) =
          lapDiffCore (I := I) (M := M) (g_fam (T : Real))
            (g_fam ((T : Real) - s)) v) :
    ∀ m : Nat, ContDiffOn Real ∞
      (fwdGalerkinLimExt hτ.le hlim m) (Ioo (0 : Real) tau) := by
  classical
  have hode := fwdGalerkinExt_ode_on (I := I) (M := M) hG hτ hlim hreg hcore
  let q : SmoothRiemannianMetric I M := g_fam (T : Real)
  let zeta : Real → C^∞⟮I, M; Real⟯ := fun s => fwdConjCoeff (I := I) (M := M) s
  have hback : Ioo (0 : Real) tau ⊆ {s : Real | (T : Real) - s ∈ D.regular} :=
    fun s hs => hreg s ⟨hs.1.le, hs.2.le⟩
  have hzeta : ContMDiffOn (I.prod 𝓘(Real, Real)) 𝓘(Real, Real) ∞
      (fun p : M × Real => (zeta p.2 : M → Real) p.1)
      ((Set.univ : Set M) ×ˢ Ioo (0 : Real) tau) := by
    simpa only [zeta, fwdConjCoeff_apply] using
      (contMDiff_const : ContMDiff (I.prod 𝓘(Real, Real)) 𝓘(Real, Real) ∞
        (fun _ : M × Real => (0 : Real))).contMDiffOn
  have hfin : ∀ k : Nat, ∀ m : Nat, ContDiffOn Real k
      (fwdGalerkinLimExt hτ.le hlim m) (Ioo (0 : Real) tau) := by
    intro k
    induction k with
    | zero =>
        intro m
        apply contDiffOn_zero.mpr
        exact (fwdGalerkinLimExt_cont hτ.le hlim m).continuousOn
    | succ k ih =>
        have hvel (m : Nat) : ContDiffOn Real k
            (fwdGalerkinLimVelocityCan hτ.le hlim m) (Ioo (0 : Real) tau) := by
          let e := TensorHs.castEquiv (I := I) (M := M) (g := q) (r := 0) (s := 0)
            (by norm_num : (((m + 1) + 2 : Nat) : Real) = ((m + 1 : Nat) : Real) + 2)
          let U : Real → TensorHs (I := I) (M := M) q 0 0
              (((m + 1 : Nat) : Real) + 2) := fun t =>
            e (fwdGalerkinLimExt hτ.le hlim ((m + 1) + 2) t)
          have hU : ContDiffOn Real k U (Ioo (0 : Real) tau) := by
            have hraw := e.contDiff.comp_contDiffOn (ih ((m + 1) + 2))
            have hfun : e ∘ fwdGalerkinLimExt hτ.le hlim ((m + 1) + 2) = U := rfl
            rw [← hfun]; exact hraw
          let Jm := tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 0)
            (by norm_num : ((m + 1 : Nat) : Real) ≤ ((m + 1 : Nat) : Real) + 2)
          let Um : Real → TensorHs (I := I) (M := M) q 0 0 ((m + 1 : Nat) : Real) :=
            fun t => Jm (U t)
          have hUm : ContDiffOn Real k Um (Ioo (0 : Real) tau) := by
            have hraw := Jm.contDiff.comp_contDiffOn hU
            have hfun : Jm ∘ U = Um := rfl
            rw [← hfun]; exact hraw
          have hfixed : ContDiffOn Real k
              (fun t => tensorScaleLaplacian (I := I) (M := M)
                (g := q) (r := 0) (s := 0) ((m + 1 : Nat) : Real) (U t))
              (Ioo (0 : Real) tau) := by
            let A := tensorScaleLaplacian (I := I) (M := M)
              (g := q) (r := 0) (s := 0) ((m + 1 : Nat) : Real)
            have hraw := A.contDiff.comp_contDiffOn hU
            have hfun : A ∘ U = fun t => A (U t) := rfl
            rw [← hfun]; exact hraw
          have hdiff : ContDiffOn Real k
              (fun t => lapDiffHs (I := I) (M := M) q
                (g_fam ((T : Real) - t)) (m + 1) (U t))
              (Ioo (0 : Real) tau) := by
            simpa only [q] using
              lapHs_dyn_on (I := I) (M := M) g_fam hG T hreg (m + 1) k U hU
          have hpot : ContDiffOn Real k
              (fun t => scalarPotHs (I := I) (M := M) q (zeta t) (m + 1) (Um t))
              (Ioo (0 : Real) tau) :=
            scalarPot_dyn_fin (I := I) (M := M) q zeta isOpen_Ioo hzeta (m + 1) k Um hUm
          have hvhs : ContDiffOn Real k
              (fwdGalerkinLimVelocityHs hτ.le hlim (m + 1)) (Ioo (0 : Real) tau) := by
            have hraw := (hfixed.add hdiff).add hpot
            with_unfolding_all
              change ContDiffOn Real k
                (fwdGalerkinLimVelocityHs hτ.le hlim (m + 1)) (Ioo (0 : Real) tau) at hraw
            exact hraw
          let Jvel := tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 0)
            (by exact_mod_cast Nat.le_succ m : (m : Real) ≤ ((m + 1 : Nat) : Real))
          have hcan : ContDiffOn Real k
              (fun t => Jvel (fwdGalerkinLimVelocityHs hτ.le hlim (m + 1) t))
              (Ioo (0 : Real) tau) := by
            have hraw := Jvel.contDiff.comp_contDiffOn hvhs
            have hfun : Jvel ∘ fwdGalerkinLimVelocityHs hτ.le hlim (m + 1) =
                fun t => Jvel (fwdGalerkinLimVelocityHs hτ.le hlim (m + 1) t) := rfl
            rw [← hfun]; exact hraw
          with_unfolding_all exact hcan
        intro m
        have hdiff : DifferentiableOn Real (fwdGalerkinLimExt hτ.le hlim m)
            (Ioo (0 : Real) tau) := fun t ht =>
          (hode m t ht).differentiableAt.differentiableWithinAt
        have hderiv_cd : ContDiffOn Real k
            (deriv (fwdGalerkinLimExt hτ.le hlim m)) (Ioo (0 : Real) tau) := by
          refine (hvel m).congr ?_
          intro t ht
          exact (hode m t ht).deriv
        simp only [Nat.cast_add, Nat.cast_one]
        rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
        refine ⟨hdiff, ?_, hderiv_cd⟩
        intro hk
        norm_num at hk
  intro m
  rw [contDiffOn_infty]
  intro k
  exact hfin k m

theorem fwdGalerkinLim_jet_mass_on
    {D : RealTimeInterval}
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (g_fam (T : Real)) 0 0}
    {V : Nat → Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam) (hτ : 0 < tau)
    (hlim : FwdIsConjGalerkinSubseq (I := I) (M := M) g_fam T tau u0 V phi ulim)
    (hreg : ∀ s ∈ Icc (0 : Real) tau, (T : Real) - s ∈ D.regular)
    (hcore : ∀ s ∈ Icc (0 : Real) tau,
      ∀ v : ScalarH2Core (I := I) (M := M) (g_fam (T : Real)),
        tensorHsZeroEquivL2 (I := I) (M := M)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) (g_fam (T : Real)) 0 0)
            (lapDiff (I := I) (M := M) g_fam T s v.1) =
          lapDiffCore (I := I) (M := M) (g_fam (T : Real))
            (g_fam ((T : Real) - s)) v) :
    ∀ ⦃a b : Real⦄, 0 < a → a ≤ b → b < tau →
      (∀ i, ContDiffOn Real ∞ (fun t => ulim t i) (Icc a b)) ∧
      ∀ (j m : Nat),
        ∃ B : Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
            (g_fam (T : Real)) 0 0 → Real,
          Summable B ∧
          ∀ i, ∀ t ∈ Icc a b,
            tensorSobolevWeight (I := I) (M := M) i (m : Real) *
              (iteratedDeriv j (fun s => ulim s i) t) ^ 2 ≤ B i := by
  classical
  have hsmooth := fwdGalerkinExt_smooth_on (I := I) (M := M) hG hτ hlim hreg hcore
  let q : SmoothRiemannianMetric I M := g_fam (T : Real)
  have htail : EigenvalueTailSummable (I := I) (M := M) q 0 0 :=
    scalar_eigen_tail (I := I) (M := M) q
  obtain ⟨p, _hp, hpsum⟩ := htail
  intro a b ha hab hb
  have hKsub : Icc a b ⊆ Ioo (0 : Real) tau :=
    fun t ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have hcoeff_smooth (i : Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) q
      0 0) : ContDiffOn Real ∞ (fun t => ulim t i) (Icc a b) := by
    let L := tensorHsCoeffL (I := I) (M := M) (g := g_fam (T : Real)) (r := 0) (s := 0)
      (a := ((0 : Nat) : Real)) i
    have hcomp : ContDiffOn Real ∞
        (fun t => L (fwdGalerkinLimExt hτ.le hlim 0 t)) (Ioo (0 : Real) tau) := by
      with_unfolding_all exact L.contDiff.comp_contDiffOn (hsmooth 0)
    have hcoeff_open : ContDiffOn Real ∞ (fun t => ulim t i) (Ioo (0 : Real) tau) := by
      refine hcomp.congr ?_
      intro t ht
      simpa only [L, q, tensorHsCoeffL_apply] using
        (fwdGalerkinLimExt_coeff hτ.le hlim 0 ⟨ht.1.le, ht.2.le⟩ i).symm
    exact hcoeff_open.mono hKsub
  refine ⟨hcoeff_smooth, ?_⟩
  intro j m
  obtain ⟨k : Nat, hk⟩ := exists_nat_gt p
  have hmp : (m : Real) + p ≤ ((m + k : Nat) : Real) := by
    rw [Nat.cast_add]; nlinarith
  let J := tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 0) hmp
  let U : Real → TensorHs (I := I) (M := M) q 0 0 ((m : Real) + p) :=
    fun t => J (fwdGalerkinLimExt hτ.le hlim (m + k) t)
  have hU : ContDiffOn Real ∞ U (Ioo (0 : Real) tau) := by
    with_unfolding_all exact J.contDiff.comp_contDiffOn (hsmooth (m + k))
  let W : Real → TensorHs (I := I) (M := M) q 0 0 ((m : Real) + p) :=
    fun t => iteratedDeriv j U t
  have hWopen : ContinuousOn W (Ioo (0 : Real) tau) := by
    have hF : ContinuousOn (iteratedFDeriv Real j U) (Ioo (0 : Real) tau) :=
      ContinuousOn.continuousOn_iteratedFDeriv hU isOpen_Ioo (by exact_mod_cast le_top)
    have hE :=
      (ContinuousMultilinearMap.piFieldEquiv Real (Fin j)
        (TensorHs (I := I) (M := M) q 0 0 ((m : Real) + p))).symm.continuous
        |>.comp_continuousOn hF
    simpa only [W, iteratedDeriv_eq_equiv_comp, Function.comp_apply] using hE
  have hW : ContinuousOn W (Icc a b) := hWopen.mono hKsub
  let jet : Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) q 0 0 → Real →
      Real :=
    fun i t => iteratedDeriv j (fun s => ulim s i) t
  have hjet (i : Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) q 0 0)
      (t : Real) (ht : t ∈ Icc a b) : (W t).coeff i = jet i t := by
    have htO : t ∈ Ioo (0 : Real) tau := hKsub ht
    let L := tensorHsCoeffL (I := I) (M := M) (g := q) (r := 0) (s := 0)
      (a := (m : Real) + p) i
    have hEq : Set.EqOn (fun z => L (U z)) (fun z => ulim z i) (Ioo (0 : Real) tau) := by
      intro z hz
      simpa only [L, U, J, q, tensorHsCoeffL_apply, tensorHsInclusion_coeff_apply] using
        fwdGalerkinLimExt_coeff hτ.le hlim (m + k) ⟨hz.1.le, hz.2.le⟩ i
    have hUt : ContDiffWithinAt Real j U (Ioo (0 : Real) tau) t :=
      (hU t htO).of_le (by exact_mod_cast le_top)
    have hcomm := DifferentialGeometry.Analysis.iteratedDerivWithin_clm_comp
      L hUt (uniqueDiffOn_Ioo (0 : Real) tau) htO
    calc
      (W t).coeff i = L (iteratedDeriv j U t) := by
        simp only [W, L, tensorHsCoeffL_apply]
      _ = L (iteratedDerivWithin j U (Ioo (0 : Real) tau) t) :=
        congrArg L (iteratedDerivWithin_of_isOpen (f := U) isOpen_Ioo htO).symm
      _ = iteratedDerivWithin j (fun z => L (U z)) (Ioo (0 : Real) tau) t := hcomm.symm
      _ = iteratedDerivWithin j (fun z => ulim z i) (Ioo (0 : Real) tau) t :=
        iteratedDerivWithin_congr hEq htO
      _ = iteratedDeriv j (fun z => ulim z i) t :=
        iteratedDerivWithin_of_isOpen isOpen_Ioo htO
      _ = jet i t := rfl
  have hneg : Summable (fun i : Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      q 0 0 => tensorSobolevWeight (I := I) (M := M) i (-(((m : Real) + p) - (m : Real)))) := by
    simpa only [tensorSobolevWeight, sub_self, add_sub_cancel_left, neg_inj] using hpsum
  obtain ⟨B, hB, hB_le⟩ :=
    mass_le_of_compact (I := I) (M := M) q hneg isCompact_Icc W hW jet
      (fun t ht i => hjet i t ht)
  refine ⟨B, hB, ?_⟩
  intro i t ht
  simpa only [jet] using hB_le i t ht

theorem fwdGalerkinLim_joint_fin_on
    {D : RealTimeInterval}
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (g_fam (T : Real)) 0 0}
    {V : Nat → Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam) (hτ : 0 < tau)
    (hlim : FwdIsConjGalerkinSubseq (I := I) (M := M) g_fam T tau u0 V phi ulim)
    (hreg : ∀ s ∈ Icc (0 : Real) tau, (T : Real) - s ∈ D.regular)
    (hcore : ∀ s ∈ Icc (0 : Real) tau,
      ∀ v : ScalarH2Core (I := I) (M := M) (g_fam (T : Real)),
        tensorHsZeroEquivL2 (I := I) (M := M)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) (g_fam (T : Real)) 0 0)
            (lapDiff (I := I) (M := M) g_fam T s v.1) =
          lapDiffCore (I := I) (M := M) (g_fam (T : Real))
            (g_fam ((T : Real) - s)) v) :
    ∀ ⦃a b : Real⦄, 0 < a → a < b → b < tau → ∀ N : Nat,
      ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real) (N : Nat)
        (fun q : Real × M =>
          scalarSpecSum (I := I) (M := M) (g_fam (T : Real))
            (fun i t => ulim t i) q.1 q.2)
        (Icc a b ×ˢ (Set.univ : Set M)) := by
  classical
  have hjet := fwdGalerkinLim_jet_mass_on (I := I) (M := M) hG hτ hlim hreg hcore
  let q : SmoothRiemannianMetric I M := g_fam (T : Real)
  have htail : EigenvalueTailSummable (I := I) (M := M) q 0 0 :=
    scalar_eigen_tail (I := I) (M := M) q
  intro a b ha hab hb N
  let a₀ : Real := a / 2
  let b₀ : Real := (b + tau) / 2
  have ha₀ : 0 < a₀ := by dsimp only [a₀]; linarith
  have hab₀ : a₀ ≤ b₀ := by dsimp only [a₀, b₀]; linarith
  have hb₀ : b₀ < tau := by dsimp only [b₀]; linarith
  obtain ⟨hcoeff, hmass⟩ := hjet ha₀ hab₀ hb₀
  have hinner : Icc a b ⊆ Ioo a₀ b₀ := fun t ht =>
    ⟨by dsimp only [a₀]; linarith [ht.1], by dsimp only [b₀]; linarith [ht.2]⟩
  refine scalar_path_recon (I := I) (M := M) q htail hab N
    (fun i t => ulim t i) isOpen_Ioo hinner ?_ ?_
  · intro i
    exact ((hcoeff i).mono Ioo_subset_Icc_self).of_le (by exact_mod_cast le_top)
  · intro j _hj m
    obtain ⟨B, hB, hB_le⟩ := hmass j m
    refine ⟨B, hB, ?_⟩
    intro i t ht
    exact hB_le i t (Ioo_subset_Icc_self (hinner ht))

theorem fwdGalerkinLim_joint_on
    {D : RealTimeInterval}
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (g_fam (T : Real)) 0 0}
    {V : Nat → Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam) (hτ : 0 < tau)
    (hlim : FwdIsConjGalerkinSubseq (I := I) (M := M) g_fam T tau u0 V phi ulim)
    (hreg : ∀ s ∈ Icc (0 : Real) tau, (T : Real) - s ∈ D.regular)
    (hcore : ∀ s ∈ Icc (0 : Real) tau,
      ∀ v : ScalarH2Core (I := I) (M := M) (g_fam (T : Real)),
        tensorHsZeroEquivL2 (I := I) (M := M)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) (g_fam (T : Real)) 0 0)
            (lapDiff (I := I) (M := M) g_fam T s v.1) =
          lapDiffCore (I := I) (M := M) (g_fam (T : Real))
            (g_fam ((T : Real) - s)) v) :
    ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real) ∞
      (fun q : Real × M =>
        scalarSpecSum (I := I) (M := M) (g_fam (T : Real))
          (fun i t => ulim t i) q.1 q.2)
      (Ioo (0 : Real) tau ×ˢ (Set.univ : Set M)) := by
  have hfin := fwdGalerkinLim_joint_fin_on (I := I) (M := M) hG hτ hlim hreg hcore
  rw [contMDiffOn_infty]
  intro N p hp
  let a : Real := p.1 / 2
  let b : Real := (p.1 + tau) / 2
  have ha : 0 < a := by dsimp only [a]; linarith [hp.1.1]
  have hab : a < b := by dsimp only [a, b]; linarith [hp.1.2]
  have hb : b < tau := by dsimp only [b]; linarith [hp.1.2]
  have hat : a < p.1 := by dsimp only [a]; linarith [hp.1.1]
  have htb : p.1 < b := by dsimp only [b]; linarith [hp.1.2]
  have hpab : p ∈ Icc a b ×ˢ (Set.univ : Set M) := ⟨⟨hat.le, htb.le⟩, Set.mem_univ _⟩
  have hnhds : Icc a b ×ˢ (Set.univ : Set M) ∈ 𝓝 p :=
    prod_mem_nhds (Icc_mem_nhds hat htb) univ_mem
  exact ((hfin ha hab hb N) p hpab).contMDiffAt hnhds |>.contMDiffWithinAt

theorem fwdGalerkinLim_grad_cont_on
    {D : RealTimeInterval}
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (g_fam (T : Real)) 0 0}
    {V : Nat → Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam) (hτ : 0 < tau)
    (hlim : FwdIsConjGalerkinSubseq (I := I) (M := M) g_fam T tau u0 V phi ulim)
    (hreg : ∀ s ∈ Icc (0 : Real) tau, (T : Real) - s ∈ D.regular)
    (hcore : ∀ s ∈ Icc (0 : Real) tau,
      ∀ v : ScalarH2Core (I := I) (M := M) (g_fam (T : Real)),
        tensorHsZeroEquivL2 (I := I) (M := M)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) (g_fam (T : Real)) 0 0)
            (lapDiff (I := I) (M := M) g_fam T s v.1) =
          lapDiffCore (I := I) (M := M) (g_fam (T : Real))
            (g_fam ((T : Real) - s)) v) :
    ContinuousOn
      (fun p : Real × M =>
        let g := (reverseFamily (I := I) (M := M)
          (fwdFlow (I := I) g_fam) (T : Real)).metric p.1
        let u := scalarSpecSum (I := I) (M := M)
          (g_fam (T : Real)) (fun k s => ulim s k) p.1
        g.inner p.2 (gradientFun (I := I) g u p.2) (gradientFun (I := I) g u p.2))
      (Set.Icc (0 : Real) (tau / 2) ×ˢ (Set.univ : Set M)) := by
  classical
  have hjoint := fwdGalerkinLim_joint_on (I := I) (M := M) hG hτ hlim hreg hcore
  have hmapTau : Set.MapsTo (fun r : Real => (T : Real) - r)
      (Set.Icc (0 : Real) tau) D.regular := fun r hr => hreg r hr
  have hmapOpen : Set.MapsTo (fun r : Real => (T : Real) - r)
      (Set.Ioo (0 : Real) tau) D.regular := fun r hr => hreg r ⟨hr.1.le, hr.2.le⟩
  let G := reverseFamily (I := I) (M := M) (fwdFlow (I := I) g_fam) (T : Real)
  let f : Real → M → Real := fun t =>
    scalarSpecSum (I := I) (M := M) (g_fam (T : Real)) (fun k s => ulim s k) t
  have hpos := gradSq_joint (I := I) G.metric isOpen_Ioo
    (rev_gram_smooth (I := I) (M := M) hG (T : Real) hmapOpen) f hjoint
  rintro ⟨t, x⟩ htx
  by_cases ht0 : t = 0
  · subst t
    have hzero := fwdGalerkinLim_grad_zero (I := I) (M := M)
      hG hτ.le hτ.le le_rfl hmapTau hlim x
    refine hzero.mono ?_
    intro p hp
    exact ⟨⟨hp.1.1, hp.1.2.trans (half_le_self hτ.le)⟩, hp.2⟩
  · have htpos : 0 < t := lt_of_le_of_ne htx.1.1 (Ne.symm ht0)
    have htl : t < tau := lt_of_le_of_lt htx.1.2 (half_lt_self hτ)
    have hopen : (t, x) ∈ Set.Ioo (0 : Real) tau ×ˢ (Set.univ : Set M) :=
      ⟨⟨htpos, htl⟩, Set.mem_univ x⟩
    have hnhds : Set.Ioo (0 : Real) tau ×ˢ (Set.univ : Set M) ∈ 𝓝 (t, x) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds hopen
    exact ((hpos (t, x) hopen).contMDiffAt hnhds).continuousAt.continuousWithinAt

theorem fwdGalerkinLim_pde_on
    {D : RealTimeInterval}
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (g_fam (T : Real)) 0 0}
    {V : Nat → Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam) (hτ : 0 < tau)
    (hlim : FwdIsConjGalerkinSubseq (I := I) (M := M) g_fam T tau u0 V phi ulim)
    (hreg : ∀ s ∈ Icc (0 : Real) tau, (T : Real) - s ∈ D.regular)
    (hcore : ∀ s ∈ Icc (0 : Real) tau,
      ∀ v : ScalarH2Core (I := I) (M := M) (g_fam (T : Real)),
        tensorHsZeroEquivL2 (I := I) (M := M)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) (g_fam (T : Real)) 0 0)
            (lapDiff (I := I) (M := M) g_fam T s v.1) =
          lapDiffCore (I := I) (M := M) (g_fam (T : Real))
            (g_fam ((T : Real) - s)) v) :
    ∀ t ∈ Ioo (0 : Real) tau, ∀ x : M,
      HasDerivAt
        (fun s => scalarSpecSum (I := I) (M := M) (g_fam (T : Real)) (fun i r => ulim r i) s x)
        (laplacianAt (I := I) (fwdFlow (I := I) g_fam) ((T : Real) - t)
            (scalarSpecSum (I := I) (M := M) (g_fam (T : Real)) (fun i r => ulim r i) t) x +
          (fwdConjCoeff (I := I) (M := M) ((T : Real) - t) : M → Real) x *
            scalarSpecSum (I := I) (M := M) (g_fam (T : Real)) (fun i r => ulim r i) t x) t := by
  classical
  let q : SmoothRiemannianMetric I M := g_fam (T : Real)
  let hc := tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0
  have htail : EigenvalueTailSummable (I := I) (M := M) q 0 0 :=
    scalar_eigen_tail (I := I) (M := M) q
  have hjet := fwdGalerkinLim_jet_mass_on (I := I) (M := M) hG hτ hlim hreg hcore
  have hlift := fwdGalerkinVelocity_lift_on (I := I) (M := M) hG hτ hlim hreg hcore
  obtain ⟨w, _hwcont, hw0, hwcan⟩ := hlift 0
  intro t ht x
  have htTau : t ∈ Icc (0 : Real) tau := ⟨ht.1.le, ht.2.le⟩
  obtain ⟨U, hUall, hscalar⟩ := fwdGalerkinLim_slice_cc (I := I) (M := M) hτ.le hlim htTau
  let f : M → Real := TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) U.toSection
  have hf : ContMDiff I 𝓘(Real, Real) ∞ f :=
    TensorRSField.scalar0_smooth (n := (∞ : WithTop ℕ∞)) U.toSection
  have hscalar' : scalarSpecSum (I := I) (M := M) q (fun i s => ulim s i) t = f := by
    simpa only [q, f] using hscalar
  let h : SmoothRiemannianMetric I M := g_fam ((T : Real) - t)
  let zeta : C^∞⟮I, M; Real⟯ := fwdConjCoeff (I := I) (M := M) ((T : Real) - t)
  let W : SmoothCcTensor q 0 0 :=
    rawTensorConnLapSmooth (I := I) q 0 0 U +
      scalarLapDiffCc (I := I) q h U +
        DifferentialGeometry.Analysis.Parabolic.TensorSpectral.scalarSmul
          (I := I) (M := M) q 0 0 zeta U
  let U3 : TensorHs (I := I) (M := M) q 0 0 (((1 : Nat) : Real) + 2) :=
    ccTensorToHs (I := I) (M := M) q 0 (((1 : Nat) : Real) + 2) U
  let U1 : TensorHs (I := I) (M := M) q 0 0 ((1 : Nat) : Real) :=
    ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real) U
  let Ubar : TensorHs (I := I) (M := M) q 0 0 (((1 : Nat) : Real) + 2) :=
    TensorHs.castEquiv (I := I) (M := M) (g := q) (r := 0) (s := 0)
      (by norm_num : ((1 + 2 : Nat) : Real) = ((1 : Nat) : Real) + 2)
      (fwdGalerkinLimExt hτ.le hlim (1 + 2) t)
  let U1bar : TensorHs (I := I) (M := M) q 0 0 ((1 : Nat) : Real) :=
    tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 0)
      (by norm_num : ((1 : Nat) : Real) ≤ ((1 : Nat) : Real) + 2) Ubar
  have hUbar : Ubar = U3 := by
    apply TensorHs.ext; funext i
    simp only [Ubar, TensorHs.castEquiv_coeff]
    have hi := congrArg
      (fun v : TensorHs (I := I) (M := M) q 0 0 (((1 + 2 : Nat) : Real)) => v.coeff i)
      (hUall (1 + 2))
    simpa only [U3, q, ccTensorToHs_coeff] using hi.symm
  have hU1bar : U1bar = U1 := by
    apply TensorHs.ext; funext i
    simp only [U1bar, tensorHsInclusion_coeff_apply]; rw [hUbar]
    simp only [U3, U1, ccTensorToHs_coeff]
  have hlapCore :
      tensorScaleLaplacian (I := I) (M := M) (g := q) (r := 0) (s := 0) ((1 : Nat) : Real) U3 =
        ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real)
          (rawTensorConnLapSmooth (I := I) q 0 0 U) := by
    simpa only [U3] using
      tensorScaleLaplacian_apply_ccTensorToHs (I := I) (M := M) q ((1 : Nat) : Real) U
  have hdiffCore :
      lapDiffHs (I := I) (M := M) q h 1 U3 =
        ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real) (scalarLapDiffCc (I := I) q h U) := by
    simpa only [q, h, U3] using lapDiffHs_apply_ccTensorToHs (I := I) (M := M) q h 1 U
  have hpotCore :
      scalarPotHs (I := I) (M := M) q zeta 1 U1 =
        ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real)
          (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.scalarSmul
            (I := I) (M := M) q 0 0 zeta U) := by
    simpa only [U1] using scalarPotHs_apply_ccTensorToHs (I := I) (M := M) q zeta 1 U
  have hvelExpand :
      fwdGalerkinLimVelocityHs hτ.le hlim 1 t =
        tensorScaleLaplacian (I := I) (M := M) (g := q) (r := 0) (s := 0) ((1 : Nat) : Real) Ubar +
          lapDiffHs (I := I) (M := M) q h 1 Ubar +
          scalarPotHs (I := I) (M := M) q zeta 1 U1bar := rfl
  have hW1 : ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real) W =
      fwdGalerkinLimVelocityHs hτ.le hlim 1 t := by
    calc
      _ = ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real)
              (rawTensorConnLapSmooth (I := I) q 0 0 U) +
            ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real) (scalarLapDiffCc (I := I) q h U) +
            ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real)
              (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.scalarSmul
                (I := I) (M := M) q 0 0 zeta U) := by simp only [W, ccTensorToHs_add]
      _ = tensorScaleLaplacian (I := I) (M := M) (g := q) (r := 0) (s := 0) ((1 : Nat) : Real) U3 +
            lapDiffHs (I := I) (M := M) q h 1 U3 +
            scalarPotHs (I := I) (M := M) q zeta 1 U1 := by
          rw [← hlapCore, ← hdiffCore, ← hpotCore]
      _ = _ := by rw [← hUbar, ← hU1bar]; exact hvelExpand.symm
  let J10 := tensorHsInclusion (I := I) (M := M) (g := q) (r := 0) (s := 0)
    (by norm_num : ((0 : Nat) : Real) ≤ ((1 : Nat) : Real))
  have hcan : J10 (ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real) W) =
      fwdGalerkinLimVelocityCan hτ.le hlim 0 t := by
    have hz := congrArg J10 hW1
    simpa only [J10, fwdGalerkinLimVelocityCan, q] using hz
  let tt : Icc (0 : Real) tau := ⟨t, htTau⟩
  have hWcoeff (i : Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) q 0 0) :
      tensorL2Coeff (I := I) (M := M) hc (SmoothCcTensor.toL2 W) i =
        (fwdGalerkinLimVelocity hτ.le hlim t).coeff i := by
    have h1 := congrArg
      (fun z : TensorHs (I := I) (M := M) q 0 0 ((0 : Nat) : Real) => z.coeff i) hcan
    have h2 := congrArg
      (fun z : TensorHs (I := I) (M := M) q 0 0 ((0 : Nat) : Real) => z.coeff i) (hwcan tt)
    have h3 := congrArg
      (fun z : TensorHs (I := I) (M := M) q 0 0 (0 : Real) => z.coeff i) (hw0 tt)
    calc
      _ = (ccTensorToHs (I := I) (M := M) q 0 ((1 : Nat) : Real) W).coeff i := by
        simpa only [hc] using
          (ccTensorToHs_coeff (I := I) (M := M) q 0 ((1 : Nat) : Real) W i).symm
      _ = (fwdGalerkinLimVelocityCan hτ.le hlim 0 t).coeff i := by
        simpa only [J10, tensorHsInclusion_coeff_apply] using h1
      _ = (w tt).coeff i := by simpa only [tt] using h2.symm
      _ = (fwdGalerkinLimVelocity hτ.le hlim t).coeff i := by
        simpa only [tt, tensorHsInclusion_coeff_apply] using h3
  let a : Real := t / 2
  let b : Real := (t + tau) / 2
  have ha : 0 < a := half_pos ht.1
  have hab : a < b := by dsimp only [a, b]; linarith [ht.2]
  have hb : b < tau := by dsimp only [b]; linarith [ht.2]
  obtain ⟨_hcoeff, hmass⟩ := hjet ha hab.le hb
  have hIcc : Icc a b ⊆ Ioo (0 : Real) tau :=
    fun s hs => ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  have htIcc : t ∈ Icc a b :=
    ⟨by dsimp only [a]; linarith [ht.1], by dsimp only [b]; linarith [ht.2]⟩
  have hat : a < t := half_lt_self ht.1
  have htb : t < b := by dsimp only [b]; linarith [ht.2]
  have hmass1 : ∀ j : Nat, j ≤ 1 → ∀ m : Nat,
      ∃ B : Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M) q 0 0 → Real,
        Summable B ∧ ∀ i s, s ∈ Icc a b →
          tensorSobolevWeight (I := I) (M := M) i (m : Real) *
            (iteratedDeriv j (fun r => ulim r i) s) ^ 2 ≤ B i := fun j _hj m => by
    simpa only [q] using hmass j m
  have hderiv :
      HasDerivAt (fun s => scalarSpecSum (I := I) (M := M) q (fun i r => ulim r i) s x)
        (scalarSpecSum (I := I) (M := M) q (fun i s => deriv (fun r => ulim r i) s) t x) t :=
    (scalarSpec_d1 (I := I) (M := M) q htail hab (fun i r => ulim r i) isOpen_Ioo hIcc
      (fun i => fwdGalerkinLim_mode_c1 hτ hlim i) hmass1 x htIcc).hasDerivAt (Icc_mem_nhds hat htb)
  have hderivSeries :
      scalarSpecSum (I := I) (M := M) q (fun i s => deriv (fun r => ulim r i) s) t x =
        scalarSpecSum (I := I) (M := M) q
          (fun i _ => (fwdGalerkinLimVelocity hτ.le hlim t).coeff i) t x := by
    unfold scalarSpecSum; apply tsum_congr; intro i
    change deriv (fun r => ulim r i) t * _ = (fwdGalerkinLimVelocity hτ.le hlim t).coeff i * _
    rw [(fwdGalerkinLim_mode_deriv hτ hlim ht i).deriv]
  have hseriesW :
      scalarSpecSum (I := I) (M := M) q
          (fun i _ => (fwdGalerkinLimVelocity hτ.le hlim t).coeff i) t x =
        TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) W.toSection x := by
    calc
      _ = scalarSpecSum (I := I) (M := M) q
          (fun i _ => tensorL2Coeff (I := I) (M := M) hc (SmoothCcTensor.toL2 W) i) 0 x := by
        unfold scalarSpecSum; apply tsum_congr; intro i
        change (fwdGalerkinLimVelocity hτ.le hlim t).coeff i * _ =
          tensorL2Coeff (I := I) (M := M) hc (SmoothCcTensor.toL2 W) i * _
        rw [hWcoeff i]
      _ = _ := congrFun (scalarSpec_cc (I := I) (M := M) q W) x
  have htime :
      HasDerivAt (fun s => scalarSpecSum (I := I) (M := M) q (fun i r => ulim r i) s x)
        (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) W.toSection x) t :=
    hderiv.congr_deriv (hderivSeries.trans hseriesW)
  have hWscalar :
      TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) W.toSection x =
        ΔG (I := I) h ⟨_, hf⟩ x + (zeta : M → Real) x * f x := by
    simp only [W, SmoothCcTensor.toSection_add, TensorRSField.scalar0_add, Pi.add_apply,
      rawLap_cc_scalar (I := I) (M := M) q U x, scalarLapDiff_eq (I := I) (M := M) q h U x,
      DifferentialGeometry.Analysis.Sobolev.scalar0_smul_cc (I := I) (M := M) q zeta U x, f]
    rw [← add_sub_assoc, add_sub_cancel_left]
  have hlap :
      laplacianAt (I := I) (fwdFlow (I := I) g_fam) ((T : Real) - t) f x =
        ΔG (I := I) h ⟨_, hf⟩ x := by
    with_unfolding_all
      simpa only [h, fwdFlow] using
        (laplacianAt_eq_delta (I := I) (M := M) (fwdFlow (I := I) g_fam)
          ((T : Real) - t) hf (by rfl) x)
  refine htime.congr_deriv ?_
  rw [hscalar', hlap]
  simpa only [zeta] using hWscalar

theorem fwd_heatpot_of_gallim_on
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {g_fam : ℝ → SmoothRiemannianMetric I M}
    {T : D.RegularTime} {tau : Real}
    {u0 : SmoothCcTensor (g_fam (T : Real)) 0 0}
    {V : Nat → Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    {phi : Nat → Nat}
    {ulim : Real → Analysis.Parabolic.TensorSpectral.TensorEigenIdx (I := I) (M := M)
      (g_fam (T : Real)) 0 0 → Real}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam) (hτ : 0 < tau)
    (hlim : FwdIsConjGalerkinSubseq (I := I) (M := M) g_fam T tau u0 V phi ulim)
    (hreg : ∀ s ∈ Icc (0 : Real) tau, (T : Real) - s ∈ D.regular)
    (hcore : ∀ s ∈ Icc (0 : Real) tau,
      ∀ v : ScalarH2Core (I := I) (M := M) (g_fam (T : Real)),
        tensorHsZeroEquivL2 (I := I) (M := M)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) (g_fam (T : Real)) 0 0)
            (lapDiff (I := I) (M := M) g_fam T s v.1) =
          lapDiffCore (I := I) (M := M) (g_fam (T : Real))
            (g_fam ((T : Real) - s)) v) :
    DifferentialGeometry.Analysis.Parabolic.IsHeatOn
      (RealTimeInterval.closed 0 tau hτ.le)
      (reverseFamily (I := I) (M := M) (fwdFlow (I := I) g_fam) (T : Real))
      (fun s x =>
        scalarSpecSum (I := I) (M := M) (g_fam (T : Real)) (fun i r => ulim r i) s x) := by
  have hjoint := fwdGalerkinLim_joint_on (I := I) (M := M) hG hτ hlim hreg hcore
  have hcont := fwdGalerkinLim_joint_cont (I := I) (M := M) hτ hlim
  have hpde := fwdGalerkinLim_pde_on (I := I) (M := M) hG hτ hlim hreg hcore
  refine
    { jointSmooth := hjoint
      jointCont := hcont
      sliceSmooth := ?_
      equation := ?_ }
  · intro s hs
    change s ∈ Icc (0 : Real) tau at hs
    obtain ⟨U, _hU, hscalar⟩ := fwdGalerkinLim_slice_cc (I := I) (M := M) hτ.le hlim hs
    rw [hscalar]
    exact TensorRSField.scalar0_smooth (n := (∞ : WithTop ℕ∞)) U.toSection
  · intro s hs x
    change s ∈ Ioo (0 : Real) tau at hs
    with_unfolding_all
      simpa only [laplacianAt, reverseFamily, fwdFlow, fwdConjCoeff_apply, mul_zero, add_zero]
        using hpde s hs x

/-- Uniform-step forward heat existence with endpoint `C¹` gradient continuity on `[0, h / 2]`,
across all base times `T ∈ [a, b]`. -/
theorem fwd_gallim_span
    {D : RealTimeInterval} (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    {a b : Real} (hab : Set.Icc a b ⊆ D.regular) :
    ∃ ρ : Real, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (T : D.RegularTime), (T : Real) ∈ Set.Icc a b →
        ∀ h : Real, ∀ hh : 0 < h, h ≤ ρ → a ≤ (T : Real) - h →
          ∀ u0 : SmoothCcTensor (g_fam (T : Real)) 0 0,
            ∃ u : Real → M → Real,
              DifferentialGeometry.Analysis.Parabolic.IsHeatOn
                (RealTimeInterval.closed 0 h hh.le)
                (reverseFamily (I := I) (M := M) (fwdFlow (I := I) g_fam) (T : Real)) u ∧
              u 0 = TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) u0.toSection ∧
              ContinuousOn
                (fun p : Real × M =>
                  normGradSqFun (I := I)
                    ((reverseFamily (I := I) (M := M) (fwdFlow (I := I) g_fam) (T : Real)).metric
                      p.1)
                    (u p.1) p.2)
                (Set.Icc (0 : Real) (h / 2) ×ˢ (Set.univ : Set M)) := by
  classical
  obtain ⟨ρg, hρg, hρgone, hgal⟩ := fwd_galerkin_span (I := I) (M := M) g_fam hG hab
  obtain ⟨ρa, hρa, _hρaone, hA20⟩ :=
    lapDiff_short_time_uniform_bound_core_apply (I := I) (M := M) g_fam hG hab
  let ρ : Real := min ρg ρa
  have hρ : 0 < ρ := lt_min hρg hρa
  have hρone : ρ ≤ 1 := (min_le_left ρg ρa).trans hρgone
  refine ⟨ρ, hρ, hρone, ?_⟩
  intro T hT h hh hhρ hleft u0
  have hhg : h ≤ ρg := hhρ.trans (min_le_left ρg ρa)
  have hha : h ≤ ρa := hhρ.trans (min_le_right ρg ρa)
  obtain ⟨_hregG, hsub⟩ := hgal T hT h hh hhg hleft
  obtain ⟨V, phi, ulim, hlim⟩ := hsub u0
  obtain ⟨hreg, _hcont, _C2, _hbound, hcore⟩ := hA20 T hT h hh hha hleft
  let u : Real → M → Real := fun s x =>
    scalarSpecSum (I := I) (M := M) (g_fam (T : Real)) (fun i r => ulim r i) s x
  refine ⟨u, fwd_heatpot_of_gallim_on (I := I) (M := M) hG hh hlim hreg hcore, ?_, ?_⟩
  · simpa only [u] using fwdGalerkinLim_initial (I := I) (M := M) hlim
  · have hgrad := fwdGalerkinLim_grad_cont_on (I := I) (M := M) hG hh hlim hreg hcore
    refine hgrad.congr ?_
    intro p _
    simp only [u, normGradSqFun_def, gradient_eq_gradFun]

omit [NeZero (Module.finrank Real E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma isHeatOn_timeShift
    {a b τ : Real} (hab : a ≤ b)
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {u : Real → M → Real}
    (hu : IsHeatOn (RealTimeInterval.closed a b hab) G u) :
    IsHeatOn (RealTimeInterval.closed (a - τ) (b - τ) (sub_le_sub_right hab τ))
      ⟨fun s => G.metric (s + τ), fun s => G.connection (s + τ),
        fun s => G.metricCompatible (s + τ)⟩
      (fun s x => u (s + τ) x) := by
  let D := RealTimeInterval.closed a b hab
  let D' := RealTimeInterval.closed (a - τ) (b - τ) (sub_le_sub_right hab τ)
  let G' : MetricConnectionFamily (I := I) (M := M) Real :=
    ⟨fun s => G.metric (s + τ), fun s => G.connection (s + τ),
      fun s => G.metricCompatible (s + τ)⟩
  refine
    { jointSmooth := ?_
      jointCont := ?_
      sliceSmooth := ?_
      equation := ?_ }
  · have hmap : ContMDiff (𝓘(Real, Real).prod I) (𝓘(Real, Real).prod I) ∞
        (fun p : Real × M => (p.1 + τ, p.2)) :=
      (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
    have hmaps : Set.MapsTo (fun p : Real × M => (p.1 + τ, p.2))
        (D'.regular ×ˢ Set.univ) (D.regular ×ˢ Set.univ) := by
      rintro ⟨s, x⟩ ⟨hs, _⟩
      exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, Set.mem_univ x⟩
    exact hu.jointSmooth.comp hmap.contMDiffOn hmaps
  · have hmap : Continuous (fun p : Real × M => (p.1 + τ, p.2)) :=
      (continuous_fst.add continuous_const).prodMk continuous_snd
    have hmaps : Set.MapsTo (fun p : Real × M => (p.1 + τ, p.2))
        (D'.carrier ×ˢ Set.univ) (D.carrier ×ˢ Set.univ) := by
      rintro ⟨s, x⟩ ⟨hs, _⟩
      exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, Set.mem_univ x⟩
    exact hu.jointCont.comp hmap.continuousOn hmaps
  · intro s hs
    exact hu.sliceSmooth (s + τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · intro s hs x
    have hs' : s + τ ∈ D.regular := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have heq := hu.equation (s + τ) hs' x
    have hadd : HasDerivAt (fun r : Real => r + τ) 1 s := (hasDerivAt_id s).add_const τ
    have hcomp := heq.comp s hadd
    simpa only [Function.comp_def, mul_one, zero_mul, add_zero, G', laplacianAt] using hcomp

omit [NeZero (Module.finrank Real E)] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] in
private lemma heat_eq_of_initial_eq_on
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {a b : Real} (hab : a ≤ b) {u v : Real → M → Real}
    (hu : IsHeatOn (RealTimeInterval.closed a b hab) G u)
    (hv : IsHeatOn (RealTimeInterval.closed a b hab) G v)
    (hinit : ∀ x : M, u a x = v a x) :
    ∀ t ∈ Set.Icc a b, ∀ x : M, u t x = v t x := by
  let G' : MetricConnectionFamily (I := I) (M := M) Real :=
    ⟨fun s => G.metric (s + a), fun s => G.connection (s + a),
      fun s => G.metricCompatible (s + a)⟩
  have hT : 0 ≤ b - a := sub_nonneg.mpr hab
  have hu' : IsHeatOn (RealTimeInterval.closed 0 (b - a) hT) G' (fun s x => u (s + a) x) := by
    have h0 := isHeatOn_timeShift (τ := a) hab G hu
    simpa only [sub_self] using h0
  have hv' : IsHeatOn (RealTimeInterval.closed 0 (b - a) hT) G' (fun s x => v (s + a) x) := by
    have h0 := isHeatOn_timeShift (τ := a) hab G hv
    simpa only [sub_self] using h0
  have heq := heat_eq_of_initial_eq (I := I) G' hT (fun s x => u (s + a) x)
    (fun s x => v (s + a) x) hu' hv' (fun x => by simpa only [zero_add] using hinit x)
  intro t ht x
  have h1 := heq (t - a) ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩ x
  simpa only [sub_add_cancel] using h1

omit [NeZero (Module.finrank Real E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma isHeatOn_glue
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {a s₁ t₁ t₂ : Real} (has : a ≤ s₁) (hst : s₁ < t₁) (htt : t₁ < t₂)
    {u v : Real → M → Real}
    (hu : IsHeatOn (RealTimeInterval.closed a t₁ (has.trans hst.le)) G u)
    (hv : IsHeatOn (RealTimeInterval.closed s₁ t₂ (hst.le.trans htt.le)) G v)
    (hmatch : ∀ t ∈ Set.Icc s₁ t₁, ∀ x : M, u t x = v t x) :
    let w : Real → M → Real := fun t x => if t ≤ t₁ then u t x else v t x
    IsHeatOn (RealTimeInterval.closed a t₂ ((has.trans hst.le).trans htt.le)) G w := by
  intro w
  have hwu : ∀ t ∈ Set.Icc a t₁, w t = u t := fun t ht => by
    funext x; dsimp only [w]
    split_ifs with hle
    · rfl
    · exact (hle ht.2).elim
  have hwv : ∀ t ∈ Set.Icc s₁ t₂, w t = v t := fun t ht => by
    funext x; dsimp only [w]
    split_ifs with hle
    · exact hmatch t ⟨ht.1, hle⟩ x
    · rfl
  refine
    { jointSmooth := ?_
      jointCont := ?_
      sliceSmooth := ?_
      equation := ?_ }
  · intro p hp
    rcases lt_or_ge p.1 t₁ with hlt | hge
    · have hmem : p ∈ Set.Ioo a t₁ ×ˢ Set.univ := ⟨⟨hp.1.1, hlt⟩, hp.2⟩
      have hopen : Set.Ioo a t₁ ×ˢ (Set.univ : Set M) ∈ 𝓝 p :=
        (isOpen_Ioo.prod isOpen_univ).mem_nhds hmem
      have hcongr : (fun q : Real × M => w q.1 q.2) =ᶠ[𝓝 p] fun q : Real × M => u q.1 q.2 := by
        filter_upwards [hopen] with q hq
        exact congrFun (hwu q.1 ⟨hq.1.1.le, hq.1.2.le⟩) q.2
      exact ((hu.jointSmooth p hmem).contMDiffAt hopen).congr_of_eventuallyEq hcongr
        |>.contMDiffWithinAt
    · have hgt : s₁ < p.1 := hst.trans_le hge
      have hmem : p ∈ Set.Ioo s₁ t₂ ×ˢ Set.univ := ⟨⟨hgt, hp.1.2⟩, hp.2⟩
      have hopen : Set.Ioo s₁ t₂ ×ˢ (Set.univ : Set M) ∈ 𝓝 p :=
        (isOpen_Ioo.prod isOpen_univ).mem_nhds hmem
      have hcongr : (fun q : Real × M => w q.1 q.2) =ᶠ[𝓝 p] fun q : Real × M => v q.1 q.2 := by
        filter_upwards [hopen] with q hq
        exact congrFun (hwv q.1 ⟨hq.1.1.le, hq.1.2.le⟩) q.2
      exact ((hv.jointSmooth p hmem).contMDiffAt hopen).congr_of_eventuallyEq hcongr
        |>.contMDiffWithinAt
  · have hcov : Set.Icc a t₂ ×ˢ (Set.univ : Set M) =
        (Set.Icc a t₁ ×ˢ Set.univ) ∪ (Set.Icc s₁ t₂ ×ˢ Set.univ) := by
      ext ⟨t, x⟩
      simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_union, Set.mem_Icc]
      constructor
      · intro ⟨ha, hb⟩
        rcases le_total t t₁ with hle | hge
        · exact Or.inl ⟨ha, hle⟩
        · exact Or.inr ⟨hst.le.trans hge, hb⟩
      · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
        · exact ⟨ha, hb.trans htt.le⟩
        · exact ⟨has.trans ha, hb⟩
    change ContinuousOn (fun q : Real × M => w q.1 q.2)
      (Set.Icc a t₂ ×ˢ (Set.univ : Set M))
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_univ)
      (isClosed_Icc.prod isClosed_univ)
    · exact hu.jointCont.congr (fun p hp => congrFun (hwu p.1 hp.1) p.2)
    · exact hv.jointCont.congr (fun p hp => congrFun (hwv p.1 hp.1) p.2)
  · intro t ht
    rcases le_total t t₁ with hle | hge
    · rw [hwu t ⟨ht.1, hle⟩]; exact hu.sliceSmooth t ⟨ht.1, hle⟩
    · rw [hwv t ⟨hst.le.trans hge, ht.2⟩]; exact hv.sliceSmooth t ⟨hst.le.trans hge, ht.2⟩
  · intro t ht x
    rcases lt_or_ge t t₁ with hlt | hge
    · have hev : (fun s => w s x) =ᶠ[𝓝 t] fun s => u s x := by
        filter_upwards [Ioo_mem_nhds ht.1 hlt] with s hs
        exact congrFun (hwu s ⟨hs.1.le, hs.2.le⟩) x
      have heq := (hu.equation t ⟨ht.1, hlt⟩ x).congr_of_eventuallyEq hev
      rwa [← hwu t ⟨ht.1.le, hlt.le⟩] at heq
    · have hgt : s₁ < t := hst.trans_le hge
      have hev : (fun s => w s x) =ᶠ[𝓝 t] fun s => v s x := by
        filter_upwards [Ioo_mem_nhds hgt ht.2] with s hs
        exact congrFun (hwv s ⟨hs.1.le, hs.2.le⟩) x
      have heq := (hv.equation t ⟨hgt, ht.2⟩ x).congr_of_eventuallyEq hev
      rwa [← hwv t ⟨hgt.le, ht.2.le⟩] at heq

omit [NeZero (Module.finrank Real E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma metricFamilySmoothOn_neg
    {D D_rev : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (hcar : ∀ r ∈ D_rev.carrier, -r ∈ D.carrier)
    (hreg : ∀ r ∈ D_rev.regular, -r ∈ D.regular) :
    MetricFamilySmoothOn (I := I) (M := M) D_rev (fun r => g_fam (-r)) where
  coeff x X Y := by
    have hneg : ContDiff ℝ ∞ (fun r : ℝ => -r) := contDiff_neg
    exact (hG.coeff x X Y).comp hneg.contDiffOn (fun r hr => hreg r hr)
  coeff_cont x X Y :=
    (hG.coeff_cont x X Y).comp continuous_neg.continuousOn (fun r hr => hcar r hr)
  metricTensor_cont := by
    let φ : {r : ℝ // r ∈ D_rev.carrier} × M → {t : ℝ // t ∈ D.carrier} × M :=
      fun q => (⟨-q.1.1, hcar q.1.1 q.1.2⟩, q.2)
    have hφ : Continuous φ :=
      ((continuous_subtype_val.comp continuous_fst).neg.subtype_mk _).prodMk continuous_snd
    exact hG.metricTensor_cont.comp hφ
  frameCompSmooth frame U hframe i j := by
    have hmap : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × M => (-p.1, p.2)) :=
      contMDiff_fst.neg.prodMk contMDiff_snd
    have hmaps : Set.MapsTo (fun p : ℝ × M => (-p.1, p.2))
        (D_rev.regular ×ˢ U) (D.regular ×ˢ U) :=
      fun p hp => ⟨hreg p.1 hp.1, hp.2⟩
    exact (hG.frameCompSmooth frame hframe i j).comp hmap.contMDiffOn hmaps

private lemma exists_Icc_pad_subset_open
    {U : Set Real} (hUo : IsOpen U) {a b : Real} (hab : a ≤ b) (hsub : Set.Icc a b ⊆ U) :
    ∃ δ : Real, 0 < δ ∧ Set.Icc (a - δ) (b + δ) ⊆ U := by
  have hcov : ∀ t : Real, ∃ r : Real, 0 < r ∧ (t ∈ Set.Icc a b → Metric.ball t r ⊆ U) := by
    intro t
    by_cases ht : t ∈ Set.Icc a b
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo t (hsub ht)
      exact ⟨r, hr, fun _ => hball⟩
    · exact ⟨1, one_pos, fun h => (ht h).elim⟩
  choose r hr_pos hr_sub using hcov
  have hcover : Set.Icc a b ⊆ ⋃ t ∈ Set.Icc a b, Metric.ball t (r t / 2) := by
    intro t ht
    exact Set.mem_biUnion ht (Metric.mem_ball_self (half_pos (hr_pos t)))
  obtain ⟨F_set, hF_sub, hF_fin, hF_cov⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun t _ => Metric.isOpen_ball) hcover
  let F : Finset Real := hF_fin.toFinset
  have hFne : F.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
    obtain ⟨t, htF_set, _⟩ := Set.mem_iUnion₂.mp (hF_cov ha_mem)
    have htF : t ∈ F := hF_fin.mem_toFinset.mpr htF_set
    simp [hemp] at htF
  let δ : Real := F.inf' hFne (fun t => r t / 2)
  have hδ : 0 < δ := (Finset.lt_inf'_iff hFne).mpr fun t _ => half_pos (hr_pos t)
  refine ⟨δ, hδ, fun s hs => ?_⟩
  let s₀ : Real := min (max s a) b
  have hs₀ : s₀ ∈ Set.Icc a b := ⟨le_min (le_max_right s a) hab, min_le_right _ _⟩
  have hdist : |s - s₀| ≤ δ := by
    dsimp only [s₀]
    rcases le_total s a with hsa | has
    · have h1 : min (max s a) b = a := by rw [max_eq_right hsa, min_eq_left hab]
      rw [h1, abs_of_nonpos (sub_nonpos.mpr hsa)]
      linarith [hs.1]
    · rcases le_total s b with hsb | hbs
      · have h1 : min (max s a) b = s := by rw [max_eq_left has, min_eq_left hsb]
        rw [h1, sub_self, abs_zero]
        exact hδ.le
      · have h1 : min (max s a) b = b := by rw [max_eq_left (hab.trans hbs), min_eq_right hbs]
        rw [h1, abs_of_nonneg (sub_nonneg.mpr hbs)]
        linarith [hs.2]
  obtain ⟨t, htF_set, htball⟩ := Set.mem_iUnion₂.mp (hF_cov hs₀)
  have htF : t ∈ F := hF_fin.mem_toFinset.mpr htF_set
  have ht_sub := hr_sub t (hF_sub htF_set)
  apply ht_sub
  rw [Metric.mem_ball, Real.dist_eq] at htball ⊢
  have hδ_le : δ ≤ r t / 2 := Finset.inf'_le (fun u => r u / 2) htF
  calc |s - t| ≤ |s - s₀| + |s₀ - t| := abs_sub_le s s₀ t
    _ < δ + r t / 2 := add_lt_add_of_le_of_lt hdist htball
    _ ≤ r t / 2 + r t / 2 := by linarith
    _ = r t := add_halves _

/-- **Global smooth forward-heat existence with endpoint `C¹` gradient continuity** on any
compact regular interval `[a, b] ⊆ D.regular`, for any smooth metric family `g_fam` and smooth
initial function `u₀ ∈ C^∞(M)`. -/
theorem fwd_exists_heat_solution_global
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    {a b : Real} (hab : a ≤ b) (hsub : Set.Icc a b ⊆ D.regular)
    (u₀ : M → Real) (hu₀ : ContMDiff I 𝓘(Real, Real) ∞ u₀) :
    ∃ u : Real → M → Real,
      DifferentialGeometry.Analysis.Parabolic.IsHeatOn
        (RealTimeInterval.closed a b hab) (fwdFlow (I := I) g_fam) u ∧
      u a = u₀ ∧
      ContinuousOn
        (fun p : Real × M => normGradSqFun (I := I) (g_fam p.1) (u p.1) p.2)
        (Set.Icc a b ×ˢ Set.univ) := by
  classical
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨fun _ x => u₀ x, ?_, rfl, ?_⟩
    · refine
        { jointSmooth := (hu₀.comp contMDiff_snd).contMDiffOn
          jointCont := (hu₀.continuous.comp continuous_snd).continuousOn
          sliceSmooth := fun _ _ => hu₀
          equation := fun t ht _ => by exfalso; exact ht.1.not_gt ht.2 }
    · have hcont : Continuous (fun p : Real × M =>
          normGradSqFun (I := I) (g_fam a) u₀ p.2) :=
        (normGradSqFun_contMDiff (I := I) (g_fam a) hu₀).continuous.comp continuous_snd
      refine hcont.continuousOn.congr ?_
      rintro ⟨t, x⟩ ⟨ht, _⟩
      have hta : t = a := le_antisymm ht.2 ht.1
      subst hta; rfl
  · obtain ⟨δ, hδ, hpad⟩ := exists_Icc_pad_subset_open D.regular_isOpen hab hsub
    let D_rev : RealTimeInterval :=
      RealTimeInterval.closed (-b - δ) (-a + δ) (by linarith)
    let g_rev : ℝ → SmoothRiemannianMetric I M := fun r => g_fam (-r)
    have hcar_rev : ∀ r ∈ D_rev.carrier, -r ∈ D.carrier := fun r hr =>
      D.regular_subset (hpad ⟨by linarith [hr.2], by linarith [hr.1]⟩)
    have hreg_rev : ∀ r ∈ D_rev.regular, -r ∈ D.regular := fun r hr =>
      hpad ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hG_rev : MetricFamilySmoothOn (I := I) (M := M) D_rev g_rev :=
      metricFamilySmoothOn_neg g_fam hG hcar_rev hreg_rev
    have hab_rev : Set.Icc (-b - δ / 2) (-a) ⊆ D_rev.regular := fun r hr =>
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    obtain ⟨ρ, hρ, _hρone, hspan⟩ := fwd_gallim_span (I := I) (M := M) g_rev hG_rev hab_rev
    let σ : Real := min (ρ / 2) (δ / 4)
    have hσ : 0 < σ := lt_min (half_pos hρ) (by linarith)
    let step : Real := σ / 2
    have hstep : 0 < step := half_pos hσ
    let h_len : Real := 2 * σ
    have hh_len : 0 < h_len := by positivity
    have hh_ρ : h_len ≤ ρ := by dsimp only [h_len, σ]; linarith [min_le_left (ρ / 2) (δ / 4)]
    have hh_δ : h_len ≤ δ / 2 := by dsimp only [h_len, σ]; linarith [min_le_right (ρ / 2) (δ / 4)]
    have hlocal : ∀ (t₀ : Real), t₀ ∈ Set.Icc a b →
        ∀ (w₀ : M → Real), ContMDiff I 𝓘(Real, Real) ∞ w₀ →
          ∃ v : Real → M → Real,
            IsHeatOn (RealTimeInterval.closed t₀ (t₀ + σ) (by linarith))
              (fwdFlow (I := I) g_fam) v ∧
            v t₀ = w₀ ∧
            ContinuousOn
              (fun p : Real × M => normGradSqFun (I := I) (g_fam p.1) (v p.1) p.2)
              (Set.Icc t₀ (t₀ + σ) ×ˢ Set.univ) := by
      intro t₀ ht₀ w₀ hw₀
      let T_rev : D_rev.RegularTime :=
        ⟨-t₀, hab_rev ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩⟩
      have hT_mem : (T_rev : Real) ∈ Set.Icc (-b - δ / 2) (-a) :=
        ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩
      have hleft_rev : -b - δ / 2 ≤ (T_rev : Real) - h_len := by
        change -b - δ / 2 ≤ -t₀ - h_len; linarith [ht₀.2, hh_δ]
      let zeta : C^∞⟮I, M; Real⟯ := ⟨w₀, hw₀⟩
      let u0_cc : SmoothCcTensor (g_rev (T_rev : Real)) 0 0 :=
        scalarCc (I := I) (M := M) (g_rev (T_rev : Real)) zeta
      obtain ⟨v_rev, hv_heat, hv_init, hv_grad⟩ :=
        hspan T_rev hT_mem h_len hh_len hh_ρ hleft_rev u0_cc
      let v : Real → M → Real := fun s x => v_rev (s - t₀) x
      have hv_rev_eq : ∀ s : Real, g_rev ((T_rev : Real) - (s - t₀)) = g_fam s := fun s => by
        change g_rev (-t₀ - (s - t₀)) = g_fam s
        simp only [g_rev, show -(-t₀ - (s - t₀)) = s by ring]
      have hv_heat_sh : IsHeatOn (RealTimeInterval.closed t₀ (t₀ + h_len) (by linarith))
          (fwdFlow (I := I) g_fam) v := by
        refine
          { jointSmooth := ?_
            jointCont := ?_
            sliceSmooth := ?_
            equation := ?_ }
        · have hmap : ContMDiff (𝓘(Real, Real).prod I) (𝓘(Real, Real).prod I) ∞
              (fun p : Real × M => (p.1 - t₀, p.2)) :=
            (contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd
          have hmaps : Set.MapsTo (fun p : Real × M => (p.1 - t₀, p.2))
              (Set.Ioo t₀ (t₀ + h_len) ×ˢ Set.univ) (Set.Ioo 0 h_len ×ˢ Set.univ) := by
            rintro ⟨s, x⟩ ⟨hs, _⟩
            exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, Set.mem_univ x⟩
          exact hv_heat.jointSmooth.comp hmap.contMDiffOn hmaps
        · have hmap : Continuous (fun p : Real × M => (p.1 - t₀, p.2)) :=
            (continuous_fst.sub continuous_const).prodMk continuous_snd
          have hmaps : Set.MapsTo (fun p : Real × M => (p.1 - t₀, p.2))
              (Set.Icc t₀ (t₀ + h_len) ×ˢ Set.univ) (Set.Icc 0 h_len ×ˢ Set.univ) := by
            rintro ⟨s, x⟩ ⟨hs, _⟩
            exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, Set.mem_univ x⟩
          exact hv_heat.jointCont.comp hmap.continuousOn hmaps
        · intro s hs
          exact hv_heat.sliceSmooth (s - t₀) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        · intro s hs x
          have hs' : s - t₀ ∈ Set.Ioo 0 h_len := ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have heq := hv_heat.equation (s - t₀) hs' x
          have hsub : HasDerivAt (fun r : Real => r - t₀) 1 s := (hasDerivAt_id s).sub_const t₀
          have hcomp := heq.comp s hsub
          have hlap_eq :
              laplacianAt (I := I) (reverseFamily (fwdFlow g_rev) (T_rev : Real)) (s - t₀)
                  (v_rev (s - t₀)) x =
                laplacianAt (I := I) (fwdFlow g_fam) s (v s) x := by
            simp only [laplacianAt, reverseFamily, hv_rev_eq s]; rfl
          simpa only [Function.comp_def, mul_one, zero_mul, add_zero, v, hlap_eq] using hcomp
      refine ⟨v, hv_heat_sh.mono (Set.Icc_subset_Icc_right (by linarith))
        (Set.Ioo_subset_Ioo_right (by linarith)), ?_, ?_⟩
      · funext x
        change v_rev (t₀ - t₀) x = w₀ x
        rw [sub_self, hv_init]
        exact congrFun (scalar0_scalarCc (I := I) (M := M) (g_rev (T_rev : Real)) zeta) x
      · have hmap : Continuous (fun p : Real × M => (p.1 - t₀, p.2)) :=
          (continuous_fst.sub continuous_const).prodMk continuous_snd
        have hmaps : Set.MapsTo (fun p : Real × M => (p.1 - t₀, p.2))
            (Set.Icc t₀ (t₀ + σ) ×ˢ Set.univ) (Set.Icc 0 (h_len / 2) ×ˢ Set.univ) := by
          rintro ⟨s, x⟩ ⟨hs, _⟩
          exact ⟨⟨by linarith [hs.1], by dsimp [h_len]; linarith [hs.2]⟩, Set.mem_univ x⟩
        have hcomp := hv_grad.comp hmap.continuousOn hmaps
        refine hcomp.congr ?_
        rintro ⟨s, x⟩ _
        change normGradSqFun (I := I) (g_fam s) (v s) x =
          normGradSqFun (I := I) (g_rev ((T_rev : Real) - (s - t₀))) (v s) x
        rw [hv_rev_eq s]
    have hind : ∀ n : ℕ, ∃ u : Real → M → Real,
        IsHeatOn (RealTimeInterval.closed a (min b (a + σ + n * step))
          (le_min hlt.le (by
            have : (0 : Real) ≤ n * step := by positivity
            linarith)))
          (fwdFlow (I := I) g_fam) u ∧
        u a = u₀ ∧
        ContinuousOn
          (fun p : Real × M => normGradSqFun (I := I) (g_fam p.1) (u p.1) p.2)
          (Set.Icc a (min b (a + σ + n * step)) ×ˢ Set.univ) := by
      intro n
      induction n with
      | zero =>
          obtain ⟨u, hu, hu0, hu_grad⟩ := hlocal a ⟨le_rfl, hlt.le⟩ u₀ hu₀
          have hmin : min b (a + σ + (0 : ℕ) * step) ≤ a + σ := by
            simp only [Nat.cast_zero, zero_mul, add_zero]; exact min_le_right _ _
          refine ⟨u, hu.mono (Set.Icc_subset_Icc_right hmin) (Set.Ioo_subset_Ioo_right hmin),
            hu0, hu_grad.mono (Set.prod_mono (Set.Icc_subset_Icc_right hmin) Set.Subset.rfl)⟩
      | succ n ih =>
          obtain ⟨u, hu, hu0, hu_grad⟩ := ih
          let tn : Real := a + σ + n * step
          let tn1 : Real := a + σ + ((n + 1 : ℕ) : Real) * step
          have htn1_eq : tn1 = tn + step := by dsimp [tn1, tn]; push_cast; ring
          have ha_tn : a ≤ tn := by
            dsimp [tn]
            have : (0 : Real) ≤ n * step := by positivity
            linarith
          have ha_tn1 : a ≤ tn1 := by rw [htn1_eq]; linarith
          by_cases hdone : b ≤ tn
          · have hmin1 : min b (a + σ + (n : Real) * step) = b := min_eq_left hdone
            have hmin2 : min b (a + σ + ((n + 1 : ℕ) : Real) * step) = b :=
              min_eq_left (hdone.trans (by dsimp [tn] at hdone ⊢; push_cast; linarith [hstep]))
            refine ⟨u, ?_, hu0, ?_⟩
            · simpa only [hmin1, hmin2] using hu
            · simpa only [hmin1, hmin2] using hu_grad
          · have htn_lt : tn < b := lt_of_not_ge hdone
            have hmin1 : min b (a + σ + (n : Real) * step) = tn := min_eq_right htn_lt.le
            have hu' : IsHeatOn (RealTimeInterval.closed a tn ha_tn)
                (fwdFlow (I := I) g_fam) u := by simpa only [hmin1] using hu
            have hu_grad' : ContinuousOn
                (fun p : Real × M => normGradSqFun (I := I) (g_fam p.1) (u p.1) p.2)
                (Set.Icc a tn ×ˢ Set.univ) := by simpa only [hmin1] using hu_grad
            let sn : Real := tn - step
            have has : a ≤ sn := by
              dsimp [sn, tn, step]
              have hmul : (0 : Real) ≤ n * (σ / 2) := by positivity
              linarith [hσ, hmul]
            have hst : sn < tn := by dsimp [sn]; linarith
            have hsn_mem : sn ∈ Set.Icc a b := ⟨has, hst.le.trans htn_lt.le⟩
            have husn_sm : ContMDiff I 𝓘(Real, Real) ∞ (u sn) :=
              hu'.sliceSmooth sn ⟨has, hst.le⟩
            obtain ⟨v, hv, hv_init, hv_grad⟩ := hlocal sn hsn_mem (u sn) husn_sm
            have hsn_end : sn + σ = tn1 := by rw [htn1_eq]; dsimp [sn, step]; ring
            have hv' : IsHeatOn
                (RealTimeInterval.closed sn tn1 (hst.le.trans (by rw [htn1_eq]; linarith)))
                (fwdFlow (I := I) g_fam) v := by simpa only [hsn_end] using hv
            have hv_grad' : ContinuousOn
                (fun p : Real × M => normGradSqFun (I := I) (g_fam p.1) (v p.1) p.2)
                (Set.Icc sn tn1 ×ˢ Set.univ) := by simpa only [hsn_end] using hv_grad
            have hu_sub := hu'.mono (D' := RealTimeInterval.closed sn tn hst.le)
              (Set.Icc_subset_Icc_left has) (Set.Ioo_subset_Ioo_left has)
            have hv_sub := hv'.mono (D' := RealTimeInterval.closed sn tn hst.le)
              (Set.Icc_subset_Icc_right (by rw [htn1_eq]; linarith))
              (Set.Ioo_subset_Ioo_right (by rw [htn1_eq]; linarith))
            have hmatch : ∀ t ∈ Set.Icc sn tn, ∀ x : M, u t x = v t x :=
              heat_eq_of_initial_eq_on (fwdFlow (I := I) g_fam) hst.le hu_sub hv_sub
                (fun x => by rw [hv_init])
            let w : Real → M → Real := fun t x => if t ≤ tn then u t x else v t x
            have hw : IsHeatOn (RealTimeInterval.closed a tn1 ha_tn1)
                (fwdFlow (I := I) g_fam) w :=
              isHeatOn_glue (fwdFlow (I := I) g_fam) has hst (by rw [htn1_eq]; linarith)
                hu' hv' hmatch
            have hwu : ∀ t ∈ Set.Icc a tn, w t = u t := fun t ht => by
              funext x; dsimp only [w]
              split_ifs with hle
              · rfl
              · exact (hle ht.2).elim
            have hwv : ∀ t ∈ Set.Icc sn tn1, w t = v t := fun t ht => by
              funext x; dsimp only [w]
              split_ifs with hle
              · exact hmatch t ⟨ht.1, hle⟩ x
              · rfl
            have hw_grad : ContinuousOn
                (fun p : Real × M => normGradSqFun (I := I) (g_fam p.1) (w p.1) p.2)
                (Set.Icc a tn1 ×ˢ Set.univ) := by
              have hcov : Set.Icc a tn1 ×ˢ (Set.univ : Set M) =
                  (Set.Icc a tn ×ˢ Set.univ) ∪ (Set.Icc sn tn1 ×ˢ Set.univ) := by
                ext ⟨t, x⟩
                simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_union, Set.mem_Icc]
                constructor
                · intro ⟨ha, hb⟩
                  rcases le_total t tn with hle | hge
                  · exact Or.inl ⟨ha, hle⟩
                  · exact Or.inr ⟨hst.le.trans hge, hb⟩
                · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
                  · exact ⟨ha, hb.trans (by rw [htn1_eq]; linarith)⟩
                  · exact ⟨has.trans ha, hb⟩
              rw [hcov]
              refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_univ)
                (isClosed_Icc.prod isClosed_univ)
              · exact hu_grad'.congr (fun p hp => by rw [hwu p.1 hp.1])
              · exact hv_grad'.congr (fun p hp => by rw [hwv p.1 hp.1])
            have hmin_le : min b tn1 ≤ tn1 := min_le_right _ _
            refine ⟨w, hw.mono (Set.Icc_subset_Icc_right hmin_le)
              (Set.Ioo_subset_Ioo_right hmin_le), ?_,
              hw_grad.mono (Set.prod_mono (Set.Icc_subset_Icc_right hmin_le) Set.Subset.rfl)⟩
            rw [hwu a ⟨le_rfl, ha_tn⟩, hu0]
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - (a + σ)) / step)
    have hN' : b ≤ a + σ + N * step := by
      have hmul := mul_lt_mul_of_pos_right hN hstep
      rw [div_mul_cancel₀ _ hstep.ne'] at hmul
      linarith
    have hminN : min b (a + σ + N * step) = b := min_eq_left hN'
    obtain ⟨u, hu, hu0, hu_grad⟩ := hind N
    refine ⟨u, ?_, hu0, ?_⟩
    · simpa only [hminN] using hu
    · simpa only [hminN] using hu_grad

end DifferentialGeometry.RicciFlow.Entropy.Forward

end
