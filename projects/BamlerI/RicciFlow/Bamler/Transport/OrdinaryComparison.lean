/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.UniformWorldline
import RicciFlow.Geometry.Flow.RicciFlow.LocalDistanceComparison
import RicciFlow.Bamler.Transport.ClosedCylinders
import RicciFlow.Analysis.Heat.Evolving.TransportContinuity
import RicciFlow.Topology.CompactFamilyBootstrap
import RicciFlow.Bamler.Transport.ExteriorLocalization

/-!
# Ordinary and transport neighborhood comparison

Bamler arXiv:2008.07093v3 Corollary 9.6(a,b), repaired actual Ricci flow setting.
Both inclusions are conditional on the same explicit supplied kernel.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Bamler.Transport
open scoped Topology ContDiff
namespace RicciFlow.Bamler.Transport
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- A closed ordinary cylinder gives a uniform transport bound at its initial slice. -/
theorem kernel_distance_le_of_ordinary_ricci
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a₀ b₀ a b t₀ r α A K T : ℝ} (hr : 0 < r) (hα : 0 < α) (hαA : α ≤ A)
    (hK : 0 ≤ K) (hT : 0 < T)
    (hslab : Icc a₀ b₀ ⊆ D.carrier) (hreg : Ioo a₀ b₀ ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a₀ b₀)
    (ha : a₀ ≤ a) (hb : b ≤ b₀) (ht₀ : t₀ ∈ Icc a b) (hgap : b - a ≤ T * r ^ 2)
    (O : M)
    (hRic : ∀ s ∈ Icc a b, ∀ y : M,
      riemannianEDistOf (S.base.metric t₀) O y < ENNReal.ofReal (A * r) →
        Real.sqrt (normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤ K / r ^ 2)
    (kernel : KernelFunction M) (hkernel : IsEvolvingHeatKernel S.base.metric a₀ b₀ kernel)
    (t : ℝ) (ht : t ∈ Icc a b) (x : M)
    (hx : riemannianEDistOf (S.base.metric t₀) O x ≤ ENNReal.ofReal (A * r)) :
    conjugateKernelDistance S.base.metric kernel hkernel ha ht₀.1 (ht₀.2.trans hb)
      ht.1 (ht.2.trans hb) O x ≤
      (2 * localWorldlineUniformConstant (Module.finrank ℝ E) α K T +
        Real.exp (K * T) * A) * r := by
  have hRicα : ∀ s ∈ Icc a b, ∀ y : M,
      riemannianEDistOf (S.base.metric t₀) O y < ENNReal.ofReal (α * r) →
        Real.sqrt (normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤ K / r ^ 2 := by
    intro s hs y hy
    exact hRic s hs y (hy.trans_le
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hαA hr.le)))
  have hm0 := kernel_worldline_moment_le_uniform S hS hr hα hK hT
    hslab hreg hg ha hb ht₀ hgap O hRicα kernel hkernel t₀ ht₀
  have hmt := kernel_worldline_moment_le_uniform S hS hr hα hK hT
    hslab hreg hg ha hb ht₀ hgap O hRicα kernel hkernel t ht
  have hcentre := conjugateKernelDistance_triangle S.base.metric kernel hkernel ha
    ht₀.1 (ht₀.2.trans hb) le_rfl (ht.1.trans (ht.2.trans hb)) ht.1 (ht.2.trans hb) O O O
  rw [conjugateKernelDistance_comm S.base.metric kernel hkernel ha le_rfl
    (ht.1.trans (ht.2.trans hb)) ht.1 (ht.2.trans hb) O O] at hcentre
  simp only [conjugateKernelDistance,conjugateKernelProbability_self] at hcentre
  have hc : conjugateKernelDistance S.base.metric kernel hkernel ha
      ht₀.1 (ht₀.2.trans hb) ht.1 (ht.2.trans hb) O O ≤
      2 * localWorldlineUniformConstant (Module.finrank ℝ E) α K T * r := by
    change (riemannianWassersteinOne _ _ _).toReal ≤ _
    linarith
  have hSR (s : ℝ) (hs : s ∈ Ioo a t) (y : M) (v : TangentSpace I y) :
      -2 * ricciTensor (S.base.metric s) y v v ≤
        deriv (fun q => (S.base.metric q).inner y v v) s := by
    have h := metricDerivAt S hS ⟨s,hreg ⟨ha.trans_lt hs.1,hs.2.trans_le (ht.2.trans hb)⟩⟩ y v v
    change HasDerivAt _ (-2 * metricRicciAt (S.base.metric s) y (vec2 v v)) s at h
    simpa only [DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor,
      SolutionOn.family_metric] using h.deriv.ge
  have hcontract := hkernel.conjugateKernelDistance_mono hg ha ht.1
    le_rfl (ht.2.trans hb) le_rfl (ht.2.trans hb) hSR O x
  rw [conjugateKernelDistance_same_time] at hcontract
  have hdist := edist_le_exp_of_local_ricci_norm S hS (mul_pos (hα.trans_le hαA) hr) O x
    (fun s hs => hslab ⟨ha.trans hs.1,hs.2.trans hb⟩)
    (fun s hs => hreg ⟨ha.trans_lt hs.1,hs.2.trans_le hb⟩) hRic ht ht₀ hx
  have htime : |t - t₀| ≤ T * r ^ 2 := by
    rw [abs_le]; constructor <;> linarith [ht.1,ht.2,ht₀.1,ht₀.2]
  have hfac : Real.exp (K / r ^ 2*|t - t₀|) ≤ Real.exp (K * T) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ K / r ^ 2 * (T * r ^ 2) := mul_le_mul_of_nonneg_left htime (div_nonneg hK (sq_nonneg r))
      _ = _ := by field_simp
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (riemannianEDistOf_ne_top _ _ _)) hdist
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
  have hxr : (riemannianEDistOf (S.base.metric t₀) O x).toReal ≤ A * r := by
    exact (ENNReal.toReal_le_toReal (riemannianEDistOf_ne_top _ _ _) ENNReal.ofReal_ne_top).mpr hx
      |>.trans_eq (ENNReal.toReal_ofReal (mul_pos (hα.trans_le hαA) hr).le)
  have hd : (riemannianEDistOf (S.base.metric t) O x).toReal ≤ Real.exp (K * T) * A * r := by
    calc
      _ ≤ Real.exp (K / r ^ 2*|t - t₀|) * (riemannianEDistOf (S.base.metric t₀) O x).toReal := hreal
      _ ≤ Real.exp (K * T) * (A * r) :=
        mul_le_mul hfac hxr ENNReal.toReal_nonneg (Real.exp_pos _).le
      _ = _ := by ring
  have htri := conjugateKernelDistance_triangle S.base.metric kernel hkernel ha
    ht₀.1 (ht₀.2.trans hb) ht.1 (ht.2.trans hb) ht.1 (ht.2.trans hb) O O x
  linarith
end RicciFlow.Bamler.Transport
namespace RicciFlow.Bamler.Transport
/-- Closed - cylinder transport coefficient at one physical scale. -/
def ordinaryTransportCoefficient (n : ℕ) (α A K T : ℝ) : ℝ :=
  2 * localWorldlineUniformConstant n α K T + Real.exp (K * T) * A
/-- The coefficient is positive when the inner radius and total duration are positive. -/
theorem ordinaryTransportCoefficient_pos (n : ℕ) {α A K T : ℝ}
    (hα : 0 < α) (hαA : α ≤ A) (hT : 0 < T) :
    0 < ordinaryTransportCoefficient n α A K T :=
  add_pos (mul_pos (by norm_num) (localWorldlineUniformConstant_pos n hα hT))
    (mul_pos (Real.exp_pos _) (hα.trans_le hαA))
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Transport - cylinder Ricci control implies inclusion of the closed ordinary cylinder.
The supplied kernel is used on its original ambient slab throughout the bootstrap. -/
theorem closed_ordinary_subset_transport_of_transport_ricci_of_duration_cap
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r α A K Tm Tp T A' : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hαA : α ≤ A) (hK : 0 ≤ K)
    (hm : 0 ≤ Tm) (hp : 0 ≤ Tp) (hT : 0 < T) (hcap : Tm + Tp ≤ T)
    (hA' : 2 * ordinaryTransportCoefficient (Module.finrank ℝ E) α A K T < A')
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (p : SlabPoint M s b) (hs : s = p.2.1 - Tm * r ^ 2)
    (kernel : KernelFunction M) (hkernel : IsEvolvingHeatKernel S.base.metric a b kernel)
    (hRic : ∀ q : SlabPoint M s b, q.2.1 ≤ p.2.1 + Tp * r ^ 2 →
      conjugateKernelDistance S.base.metric kernel hkernel has p.2.2.1 p.2.2.2
        q.2.2.1 q.2.2.2 p.1 q.1 < A' * r →
      Real.sqrt (normSq0S (S.base.metric q.2.1) q.1 2 (S.ricciAt q.2.1 q.1)) ≤ K / r ^ 2) :
    ∀ q ∈ closedScaledOrdinaryCylinder (S.base.metric p.2.1) p (A * r) (Tm * r ^ 2) (Tp * r ^ 2) 1,
      conjugateKernelDistance S.base.metric kernel hkernel has p.2.2.1 p.2.2.2
        q.2.2.1 q.2.2.2 p.1 q.1 < A' * r := by
  let C := ordinaryTransportCoefficient (Module.finrank ℝ E) α A K T
  have hC : 0 < C := ordinaryTransportCoefficient_pos (Module.finrank ℝ E) hα hαA hT
  have hApos : 0 < A' := by linarith
  let F : SlabPoint M s b → ℝ := fun q =>
    conjugateKernelDistance S.base.metric kernel hkernel has p.2.2.1 p.2.2.2
      q.2.2.1 q.2.2.2 p.1 q.1
  let cylinder :=
    closedScaledOrdinaryCylinder (S.base.metric p.2.1) p (A * r) (Tm * r ^ 2) (Tp * r ^ 2)
  have hSR (u : ℝ) (hu : u ∈ Ioo a b) (y : M) (v : TangentSpace I y) :
      -2 * ricciTensor (S.base.metric u) y v v ≤
        deriv (fun z => (S.base.metric z).inner y v v) u := by
    have h := metricDerivAt S hS ⟨u,hreg hu⟩ y v v
    change HasDerivAt _ (-2 * metricRicciAt (S.base.metric u) y (vec2 v v)) u at h
    simpa only [DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor,
      SolutionOn.family_metric] using h.deriv.ge
  have hzero : ∀ q ∈ cylinder 0, F q < A' * r := by
    intro q hq
    have htime : q.2.1 = p.2.1 := by
      have h1 := hq.1; have h2 := hq.2.1
      simp only [pow_two,mul_zero,sub_zero,add_zero] at h1 h2
      exact le_antisymm h2 h1
    have hx : riemannianEDistOf (S.base.metric p.2.1) p.1 q.1 = 0 := by
      have hh := hq.2.2
      simpa only [mul_zero,ENNReal.ofReal_zero,le_zero_iff] using hh
    have hc := hkernel.conjugateKernelDistance_mono hg has p.2.2.1 le_rfl p.2.2.2
      (le_of_eq htime.symm) q.2.2.2
      (fun u hu => hSR u ⟨has.trans_lt hu.1,hu.2.trans_le p.2.2.2⟩) p.1 q.1
    simp only [htime,conjugateKernelDistance_same_time,hx,ENNReal.toReal_zero] at hc
    simpa only [F,htime] using hc.trans_lt (mul_pos hApos hr)
  have himprove : ∀ ρ ∈ Ioc (0:ℝ) 1,
      (∀ q ∈ cylinder ρ, F q < A' * r) → ∀ q ∈ cylinder ρ, F q ≤ A' * r / 2 := by
    intro ρ hρ hgood q hq
    have hρr : 0 < ρ * r := mul_pos hρ.1 hr
    have hρrle : ρ * r ≤ r := by nlinarith [mul_nonneg (sub_nonneg.mpr hρ.2) hr.le]
    have hsqle : (ρ * r) ^ 2 ≤ r ^ 2 := (sq_le_sq₀ hρr.le hr.le).mpr hρrle
    let l := p.2.1 - Tm * (ρ * r) ^ 2
    let u := min b (p.2.1 + Tp * (ρ * r) ^ 2)
    have hsl : s ≤ l := by
      rw [hs]; dsimp only [l]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left hsqle hm) _
    have hlp : l ≤ p.2.1 := by dsimp only [l]; nlinarith [mul_nonneg hm (sq_nonneg (ρ * r))]
    have hpu : p.2.1 ≤ u := le_min p.2.2.2 (by
      nlinarith [mul_nonneg hp (sq_nonneg (ρ * r))])
    have hub : u ≤ b := min_le_left _ _
    have hqt : q.2.1 ∈ Icc l u := by
      refine ⟨?_,le_min q.2.2.2 ?_⟩
      · have hh := hq.1
        dsimp only [l]; nlinarith
      · have hh := hq.2.1
        nlinarith
    have hgap : u - l ≤ (Tm + Tp) * (ρ * r) ^ 2 := by
      have hu := min_le_right b (p.2.1 + Tp * (ρ * r) ^ 2)
      dsimp only [l,u]; linarith
    have hgapT : u - l ≤ T * (ρ * r) ^ 2 :=
      hgap.trans (mul_le_mul_of_nonneg_right hcap (sq_nonneg (ρ * r)))
    have hscale : K / r ^ 2 ≤ K / (ρ * r) ^ 2 :=
      div_le_div_of_nonneg_left hK (sq_pos_of_pos hρr) hsqle
    have hRic' : ∀ t ∈ Icc l u, ∀ x : M,
        riemannianEDistOf (S.base.metric p.2.1) p.1 x < ENNReal.ofReal (A * (ρ * r)) →
          Real.sqrt (normSq0S (S.base.metric t) x 2 (S.ricciAt t x)) ≤ K / (ρ * r) ^ 2 := by
      intro t ht x hx
      let z : SlabPoint M s b := (x,⟨t,hsl.trans ht.1,ht.2.trans hub⟩)
      have hz : z ∈ cylinder ρ := by
        change p.2.1 - (Tm * r ^ 2) * ρ ^ 2 ≤ t ∧ t ≤ p.2.1 + (Tp * r ^ 2) * ρ ^ 2 ∧
          riemannianEDistOf (S.base.metric p.2.1) p.1 x ≤ ENNReal.ofReal ((A * r) * ρ)
        refine ⟨?_,?_,?_⟩
        · have hh := ht.1; dsimp only [l] at hh; nlinarith
        · have hh := ht.2.trans (min_le_right _ _); nlinarith
        · simpa only [mul_assoc,mul_comm,mul_left_comm] using hx.le
      have hzt : z.2.1 ≤ p.2.1 + Tp * r ^ 2 :=
        (ht.2.trans (min_le_right _ _)).trans
          (add_le_add_right (mul_le_mul_of_nonneg_left hsqle hp) _)
      exact (hRic z hzt (hgood z hz)).trans hscale
    have hx : riemannianEDistOf (S.base.metric p.2.1) p.1 q.1 ≤ ENNReal.ofReal (A * (ρ * r)) := by
      simpa only [mul_assoc,mul_comm,mul_left_comm] using hq.2.2
    have hbound := kernel_distance_le_of_ordinary_ricci S hS hρr hα hαA hK hT
      hslab hreg hg (has.trans hsl) hub ⟨hlp,hpu⟩ hgapT p.1 hRic' kernel hkernel
      q.2.1 hqt q.1 hx
    have hmono := hkernel.conjugateKernelDistance_mono hg has hsl hlp p.2.2.2
      hqt.1 q.2.2.2
      (fun t ht => hSR t ⟨has.trans_lt ht.1,ht.2.trans_le (hlp.trans p.2.2.2)⟩) p.1 q.1
    have hbnd : F q ≤ C * (ρ * r) := hmono.trans hbound
    have hCr : C * (ρ * r) ≤ C * r := mul_le_mul_of_nonneg_left hρrle hC.le
    have hmargin : C * r ≤ A' * r / 2 := by nlinarith [mul_pos (sub_pos.mpr hA') hr]
    exact hbnd.trans (hCr.trans hmargin)
  have h := TopologicalSpace.compact_family_bootstrap cylinder F
    (show A' * r / 2 < A' * r by nlinarith [mul_pos hApos hr])
    (isCompact_closedScaledOrdinaryCylinder_graph _ _ _ _ _)
    (hkernel.continuous_conjugateKernelDistance has p.2.2.1 p.2.2.2 p.1)
    hzero (fun ρ hρ => closedScaledOrdinaryCylinder_subset_closure_smaller _ _
      (mul_pos (hα.trans_le hαA) hr) hρ.1) himprove
  exact h 1 ⟨by norm_num,le_rfl⟩

/-- Compatibility specialization preserving the original threshold and public type. -/
theorem closed_ordinary_subset_transport_of_transport_ricci
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r α A K Tm Tp A' : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hαA : α ≤ A) (hK : 0 ≤ K)
    (hm : 0 ≤ Tm) (hp : 0 ≤ Tp) (hT : 0 < Tm + Tp)
    (hA' : 2 * ordinaryTransportCoefficient (Module.finrank ℝ E) α A K (Tm + Tp) < A')
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (p : SlabPoint M s b) (hs : s = p.2.1 - Tm * r ^ 2)
    (kernel : KernelFunction M) (hkernel : IsEvolvingHeatKernel S.base.metric a b kernel)
    (hRic : ∀ q : SlabPoint M s b, q.2.1 ≤ p.2.1 + Tp * r ^ 2 →
      conjugateKernelDistance S.base.metric kernel hkernel has p.2.2.1 p.2.2.2
        q.2.2.1 q.2.2.2 p.1 q.1 < A' * r →
      Real.sqrt (normSq0S (S.base.metric q.2.1) q.1 2 (S.ricciAt q.2.1 q.1)) ≤ K / r ^ 2) :
    ∀ q ∈ closedScaledOrdinaryCylinder (S.base.metric p.2.1) p (A * r) (Tm * r ^ 2) (Tp * r ^ 2) 1,
      conjugateKernelDistance S.base.metric kernel hkernel has p.2.2.1 p.2.2.2
        q.2.2.1 q.2.2.2 p.1 q.1 < A' * r := by
  exact closed_ordinary_subset_transport_of_transport_ricci_of_duration_cap
    S hS hr hα hαA hK hm hp hT le_rfl
    hA' hslab hreg hg has p hs kernel hkernel hRic

end RicciFlow.Bamler.Transport
namespace RicciFlow.Bamler.Transport
/-- A dimensionless threshold for the forward ordinary - to - transport comparison. -/
def ordinaryComparisonForwardThreshold (n : ℕ) (α A K Tm Tp : ℝ) : ℝ :=
  max (A + 1) (2 * ordinaryTransportCoefficient n α A K (Tm + Tp) + 1)
/-- A numerical comparison threshold at an independent positive duration cap. -/
def ordinaryComparisonForwardCapThreshold (n : ℕ) (α A K T : ℝ) : ℝ :=
  max (A + 1) (2 * ordinaryTransportCoefficient n α A K T + 1)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Corollary 9.6(a,b), for actual Ricci flow and one supplied kernel: either
ordinary - cylinder or transport - cylinder Ricci control gives the forward inclusion. -/
theorem ordinaryNeighborhood_subset_transportNeighborhood_of_duration_cap
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b r α A K Tm Tp T A' : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hαA : α ≤ A) (hK : 0 ≤ K)
    (hm : 0 ≤ Tm) (hp : 0 ≤ Tp) (hT : 0 < T) (hcap : Tm + Tp ≤ T)
    (hA' : ordinaryComparisonForwardCapThreshold (Module.finrank ℝ E) α A K T ≤ A')
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (kernel : KernelFunction M) (hkernel : IsEvolvingHeatKernel S.base.metric a b kernel)
    (p : SlabPoint M a b) (ha : a ≤ p.2.1 - Tm * r ^ 2)
    (hRic :
      (∀ q ∈ ordinaryNeighborhood S.base.metric p (A * r) (Tm * r ^ 2) (Tp * r ^ 2),
        Real.sqrt (normSq0S (S.base.metric q.2.1) q.1 2 (S.ricciAt q.2.1 q.1)) ≤ K / r ^ 2) ∨
      (∀ q ∈ transportNeighborhood S.base.metric kernel hkernel p
          (A' * r) (Tm * r ^ 2) (Tp * r ^ 2),
        Real.sqrt (normSq0S (S.base.metric q.2.1) q.1 2 (S.ricciAt q.2.1 q.1)) ≤ K / r ^ 2)) :
    ordinaryNeighborhood S.base.metric p (A * r) (Tm * r ^ 2) (Tp * r ^ 2) ⊆
      transportNeighborhood S.base.metric kernel hkernel p (A' * r) (Tm * r ^ 2) (Tp * r ^ 2) := by
  have hAlarge : A < A' := by
    have hh := (le_max_left (A + 1)
      (2 * ordinaryTransportCoefficient (Module.finrank ℝ E) α A K T + 1)).trans hA'
    linarith
  have hC := ordinaryTransportCoefficient_pos (Module.finrank ℝ E) (K := K) hα hαA hT
  have hmargin : 2 * ordinaryTransportCoefficient (Module.finrank ℝ E) α A K T < A' := by
    have hh := (le_max_right (A + 1)
      (2 * ordinaryTransportCoefficient (Module.finrank ℝ E) α A K T + 1)).trans hA'
    linarith
  let s := p.2.1 - Tm * r ^ 2
  have hsp : s ≤ p.2.1 := by dsimp only [s]; nlinarith [mul_nonneg hm (sq_nonneg r)]
  let p' : SlabPoint M s b := (p.1,⟨p.2.1,hsp,p.2.2.2⟩)
  intro q hq
  have hx : riemannianEDistOf (S.base.metric p.2.1) p.1 q.1 < ENNReal.ofReal (A * r) := by
    apply (ENNReal.toReal_lt_toReal (riemannianEDistOf_ne_top _ _ _) ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal (mul_pos (hα.trans_le hαA) hr).le] using hq.2.2
  refine ⟨ha,hsp,hq.1,hq.2.1,?_⟩
  rcases hRic with hRic|hRic
  · let u := min b (p.2.1 + Tp * r ^ 2)
    have hpu : p.2.1 ≤ u := le_min p.2.2.2 (by nlinarith [mul_nonneg hp (sq_nonneg r)])
    have hub : u ≤ b := min_le_left _ _
    have hqt : q.2.1 ∈ Icc s u := ⟨hq.1,le_min q.2.2.2 hq.2.1⟩
    have hgap : u - s ≤ (Tm + Tp) * r ^ 2 := by
      have hh := min_le_right b (p.2.1 + Tp * r ^ 2)
      dsimp only [s,u]; linarith
    have hgapT : u - s ≤ T * r ^ 2 :=
      hgap.trans (mul_le_mul_of_nonneg_right hcap (sq_nonneg r))
    have hRic' : ∀ t ∈ Icc s u, ∀ x : M,
        riemannianEDistOf (S.base.metric p.2.1) p.1 x < ENNReal.ofReal (A * r) →
          Real.sqrt (normSq0S (S.base.metric t) x 2 (S.ricciAt t x)) ≤ K / r ^ 2 := by
      intro t ht x hx
      let z : SlabPoint M a b := (x,⟨t,ha.trans ht.1,ht.2.trans hub⟩)
      exact hRic z ⟨ht.1,ht.2.trans (min_le_right _ _),ENNReal.toReal_lt_of_lt_ofReal hx⟩
    have hbnd := kernel_distance_le_of_ordinary_ricci S hS hr hα hαA hK hT
      hslab hreg hg ha hub ⟨hsp,hpu⟩ hgapT p.1 hRic' kernel hkernel q.2.1 hqt q.1 hx.le
    have hcA : ordinaryTransportCoefficient (Module.finrank ℝ E) α A K T < A' := by
      linarith
    exact hbnd.trans_lt (mul_lt_mul_of_pos_right hcA hr)
  · have hRic' (z : SlabPoint M s b) (hzt : z.2.1 ≤ p'.2.1 + Tp * r ^ 2)
        (hd : conjugateKernelDistance S.base.metric kernel hkernel ha p'.2.2.1 p'.2.2.2
          z.2.2.1 z.2.2.2 p'.1 z.1 < A' * r) :
        Real.sqrt (normSq0S (S.base.metric z.2.1) z.1 2 (S.ricciAt z.2.1 z.1)) ≤ K / r ^ 2 := by
      let z' : SlabPoint M a b := (z.1,⟨z.2.1,ha.trans z.2.2.1,z.2.2.2⟩)
      exact hRic z' ⟨ha,hsp,z.2.2.1,hzt,hd⟩
    have hbnd := closed_ordinary_subset_transport_of_transport_ricci_of_duration_cap
      S hS hr hα hαA hK hm hp hT hcap
      hmargin hslab hreg hg ha p' rfl kernel hkernel hRic'
    let q' : SlabPoint M s b := (q.1,⟨q.2.1,hq.1,q.2.2.2⟩)
    apply hbnd q'
    change p.2.1 - (Tm * r ^ 2) * 1 ^ 2 ≤ q.2.1 ∧ q.2.1 ≤ p.2.1 + (Tp * r ^ 2) * 1 ^ 2 ∧
      riemannianEDistOf (S.base.metric p.2.1) p.1 q.1 ≤ ENNReal.ofReal ((A * r) * 1)
    simpa only [one_pow,mul_one] using ⟨hq.1,hq.2.1,hx.le⟩

/-- Compatibility specialization preserving the original threshold and public type. -/
theorem ordinaryNeighborhood_subset_transportNeighborhood
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b r α A K Tm Tp A' : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hαA : α ≤ A) (hK : 0 ≤ K)
    (hm : 0 ≤ Tm) (hp : 0 ≤ Tp)
    (hA' : ordinaryComparisonForwardThreshold (Module.finrank ℝ E) α A K Tm Tp ≤ A')
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (kernel : KernelFunction M) (hkernel : IsEvolvingHeatKernel S.base.metric a b kernel)
    (p : SlabPoint M a b) (ha : a ≤ p.2.1 - Tm * r ^ 2)
    (hRic :
      (∀ q ∈ ordinaryNeighborhood S.base.metric p (A * r) (Tm * r ^ 2) (Tp * r ^ 2),
        Real.sqrt (normSq0S (S.base.metric q.2.1) q.1 2 (S.ricciAt q.2.1 q.1)) ≤ K / r ^ 2) ∨
      (∀ q ∈ transportNeighborhood S.base.metric kernel hkernel p
          (A' * r) (Tm * r ^ 2) (Tp * r ^ 2),
        Real.sqrt (normSq0S (S.base.metric q.2.1) q.1 2 (S.ricciAt q.2.1 q.1)) ≤ K / r ^ 2)) :
    ordinaryNeighborhood S.base.metric p (A * r) (Tm * r ^ 2) (Tp * r ^ 2) ⊆
      transportNeighborhood S.base.metric kernel hkernel p (A' * r) (Tm * r ^ 2) (Tp * r ^ 2) := by
  have hAlarge : A < A' := by
    have hh := (le_max_left (A + 1)
      (2 * ordinaryTransportCoefficient (Module.finrank ℝ E) α A K (Tm + Tp) + 1)).trans hA'
    linarith
  by_cases hT : 0 < Tm + Tp
  swap
  · have hm0 : Tm = 0 := by linarith
    have hp0 : Tp = 0 := by linarith
    subst Tm; subst Tp
    simp only [zero_mul,transportNeighborhood_zero_duration]
    intro q hq
    change p.2.1 - 0 ≤ q.2.1 ∧ q.2.1 ≤ p.2.1 + 0 ∧
      (riemannianEDistOf (S.base.metric p.2.1) p.1 q.1).toReal < A * r at hq
    refine ⟨by linarith [hq.1,hq.2.1],?_⟩
    exact hq.2.2.trans_le (mul_le_mul_of_nonneg_right hAlarge.le hr.le)
  exact ordinaryNeighborhood_subset_transportNeighborhood_of_duration_cap
    S hS hr hα hαA hK hm hp hT le_rfl
    hA' hslab hreg hg kernel hkernel p ha hRic

end RicciFlow.Bamler.Transport

namespace RicciFlow.Bamler.Transport
/-- A dimensionless threshold for transport - to - ordinary comparison. -/
def ordinaryComparisonReverseThreshold (n : ℕ) (A K Tm Tp : ℝ) : ℝ :=
  max (A + 1) (Real.exp (K * (Tm + Tp)) *
    (2 * A + 4 * localWorldlineUniformConstant n 1 K (Tm + Tp) + 4))
/-- A numerical comparison threshold at an independent positive duration cap. -/
def ordinaryComparisonReverseCapThreshold (n : ℕ) (A K T : ℝ) : ℝ :=
  max (A + 1) (Real.exp (K * T) *
    (2 * A + 4 * localWorldlineUniformConstant n 1 K T + 4))
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Corollary9.6(b) on the original ambient slab, conditional on one explicit kernel. -/
theorem transportNeighborhood_subset_ordinaryNeighborhood_of_duration_cap
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b r A K Tm Tp T A' : ℝ}
    (hr : 0 < r) (hA : 0 < A) (hK : 0 ≤ K) (hm : 0 ≤ Tm) (hp : 0 ≤ Tp)
    (hT : 0 < T) (hcap : Tm + Tp ≤ T)
    (hA' : ordinaryComparisonReverseCapThreshold (Module.finrank ℝ E) A K T ≤ A')
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (kernel : KernelFunction M) (hkernel : IsEvolvingHeatKernel S.base.metric a b kernel)
    (p : SlabPoint M a b) (ha : a ≤ p.2.1 - Tm * r ^ 2)
    (hRic : ∀ q ∈ ordinaryNeighborhood S.base.metric p (A' * r) (Tm * r ^ 2) (Tp * r ^ 2),
      Real.sqrt (normSq0S (S.base.metric q.2.1) q.1 2 (S.ricciAt q.2.1 q.1)) ≤ K / r ^ 2) :
    transportNeighborhood S.base.metric kernel hkernel p (A * r) (Tm * r ^ 2) (Tp * r ^ 2) ⊆
      ordinaryNeighborhood S.base.metric p (A' * r) (Tm * r ^ 2) (Tp * r ^ 2) := by
  have hAlarge : A < A' := by
    have hh := (le_max_left (A + 1) (Real.exp (K * T) *
      (2 * A + 4 * localWorldlineUniformConstant (Module.finrank ℝ E) 1 K T + 4))).trans hA'
    linarith
  let C := localWorldlineUniformConstant (Module.finrank ℝ E) 1 K T
  have hC : 0 < C := localWorldlineUniformConstant_pos (Module.finrank ℝ E) (by norm_num) hT
  have hexp : 1 ≤ Real.exp (K * T) := Real.one_le_exp_iff.mpr (mul_nonneg hK hT.le)
  have hbig : Real.exp (K * T) * (2 * A + 4 * C + 4) ≤ A' :=
    (le_max_right _ _).trans hA'
  have hunit : 1 ≤ A' := by
    have hinner : 1 ≤ 2 * A + 4 * C + 4 := by linarith
    have hh := mul_le_mul hexp hinner (by norm_num : (0:ℝ) ≤ 1) (Real.exp_pos _).le
    have hh' : 1 ≤ Real.exp (K * T) * (2 * A + 4 * C + 4) := by
      simpa only [one_mul] using hh
    exact hh'.trans hbig
  have hApos : 0 < A' := hA.trans hAlarge
  let R := Real.exp (-(K * T)) * A'
  have hcancel : Real.exp (-(K * T)) * Real.exp (K * T) = 1 := by
    rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hRlower : 2 * A + 4 * C + 4 ≤ R := by
    have hh := mul_le_mul_of_nonneg_left hbig (Real.exp_pos (-(K * T))).le
    simpa only [←mul_assoc,hcancel,one_mul] using hh
  have hR : 2 ≤ R := by linarith
  have hRpos : 0 < R := by linarith
  have hthreshold :
      A + C + localWorldlineUniformConstant (Module.finrank ℝ E) 1 K T < R / 2 := by
    change A + C + C < R / 2
    linarith
  let s := p.2.1 - Tm * r ^ 2
  let u := min b (p.2.1 + Tp * r ^ 2)
  have hsp : s ≤ p.2.1 := by dsimp only [s]; nlinarith [mul_nonneg hm (sq_nonneg r)]
  have hpu : p.2.1 ≤ u := le_min p.2.2.2 (by nlinarith [mul_nonneg hp (sq_nonneg r)])
  have hsu : s ≤ u := hsp.trans hpu
  have hub : u ≤ b := min_le_left _ _
  have hgap : u - s ≤ (Tm + Tp) * r ^ 2 := by
    have hh := min_le_right b (p.2.1 + Tp * r ^ 2)
    dsimp only [s,u]; linarith
  have hgapT : u - s ≤ T * r ^ 2 :=
    hgap.trans (mul_le_mul_of_nonneg_right hcap (sq_nonneg r))
  have hRiclarge : ∀ t ∈ Icc s u, ∀ y : M,
      riemannianEDistOf (S.base.metric p.2.1) p.1 y < ENNReal.ofReal (A' * r) →
        Real.sqrt (normSq0S (S.base.metric t) y 2 (S.ricciAt t y)) ≤ K / r ^ 2 := by
    intro t ht y hy
    let z : SlabPoint M a b := (y,⟨t,ha.trans ht.1,ht.2.trans hub⟩)
    exact hRic z ⟨ht.1,ht.2.trans (min_le_right _ _),ENNReal.toReal_lt_of_lt_ofReal hy⟩
  have hRicunit : ∀ t ∈ Icc s u, ∀ y : M,
      riemannianEDistOf (S.base.metric p.2.1) p.1 y < ENNReal.ofReal (1 * r) →
        Real.sqrt (normSq0S (S.base.metric t) y 2 (S.ricciAt t y)) ≤ K / r ^ 2 := by
    intro t ht y hy
    exact hRiclarge t ht y (hy.trans_le
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hunit hr.le)))
  have hcenter := kernel_worldline_moment_le_uniform S hS hr (by norm_num) hK hT
    hslab hreg hg ha hub ⟨hsp,hpu⟩ hgapT p.1 hRicunit kernel hkernel p.2.1 ⟨hsp,hpu⟩
  have hphys : 0 ≤ K / r ^ 2 := div_nonneg hK (sq_nonneg r)
  have hproduct : K / r ^ 2 * (T * r ^ 2) = K * T := by field_simp
  have hsup : Real.timeDisplacementSup s u p.2.1 ≤ T * r ^ 2 := by
    rw [Real.timeDisplacementSup_eq_max hsu,
      abs_of_nonpos (sub_nonpos.mpr hsp),abs_of_nonneg (sub_nonneg.mpr hpu)]
    apply max_le <;> linarith
  have hfactor :
      R * r ≤ Real.exp (-(K / r ^ 2 * Real.timeDisplacementSup s u p.2.1)) * (A' * r) := by
    have hh := mul_le_mul_of_nonneg_left hsup hphys
    rw [hproduct] at hh
    have hh' := mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg hh)) (mul_pos hApos hr).le
    simpa only [R,mul_assoc] using hh'
  have hcontain := ball_subset_of_local_ricci_norm S hS hphys p.1
    (fun t ht => hslab ⟨ha.trans ht.1,ht.2.trans hub⟩)
    (fun t ht => hreg ⟨ha.trans_lt ht.1,ht.2.trans_le hub⟩)
    hRiclarge (show s ∈ Icc s u from ⟨le_rfl,hsu⟩) ⟨hsp,hpu⟩
  have hRicsmall : ∀ t ∈ Icc s u, ∀ y : M,
      riemannianEDistOf (S.base.metric s) p.1 y < ENNReal.ofReal (R * r) →
        Real.sqrt (normSq0S (S.base.metric t) y 2 (S.ricciAt t y)) ≤ K / r ^ 2 := by
    intro t ht y hy
    exact hRiclarge t ht y (hcontain (hy.trans_le (ENNReal.ofReal_le_ofReal hfactor)))
  rintro q ⟨_,_,hsq,hqt,hd⟩
  have hqt' : q.2.1 ∈ Icc s u := ⟨hsq,le_min q.2.2.2 hqt⟩
  have hcost : (riemannianWassersteinOne (S.base.metric s) (Measure.dirac p.1).toProbabilityMeasure
      (conjugateKernelProbability S.base.metric kernel hkernel ha hsq q.2.2.2 q.1)).toReal <
      (A + C) * r := by
    have htri := riemannianWassersteinOne_toReal_triangle (S.base.metric s)
      (Measure.dirac p.1).toProbabilityMeasure
      (conjugateKernelProbability S.base.metric kernel hkernel ha hsp p.2.2.2 p.1)
      (conjugateKernelProbability S.base.metric kernel hkernel ha hsq q.2.2.2 q.1)
    rw [riemannianWassersteinOne_comm (S.base.metric s) (Measure.dirac p.1).toProbabilityMeasure
      (conjugateKernelProbability S.base.metric kernel hkernel ha hsp p.2.2.2 p.1)] at htri
    dsimp only [distanceAt,conjugateKernelDistance] at hd
    change (riemannianWassersteinOne _ _ _).toReal ≤ C * r at hcenter
    linarith
  have hhalf := kernel_small_dirac_cost_implies_half_ball S hS hr hK hT hR hthreshold
    hslab hreg hg ha hsu hub hgapT p.1 hRicsmall kernel hkernel q.2.1 hqt' q.1 hcost
  have hx : riemannianEDistOf (S.base.metric s) p.1 q.1 ≤ ENNReal.ofReal (R * r) := by
    apply (ENNReal.toReal_le_toReal (riemannianEDistOf_ne_top _ _ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (mul_pos hRpos hr).le]
    linarith [mul_pos hRpos hr]
  have hdist := edist_le_exp_of_local_ricci_norm S hS (mul_pos hRpos hr) p.1 q.1
    (fun t ht => hslab ⟨ha.trans ht.1,ht.2.trans hub⟩)
    (fun t ht => hreg ⟨ha.trans_lt ht.1,ht.2.trans_le hub⟩)
    hRicsmall ⟨hsp,hpu⟩ (show s ∈ Icc s u from ⟨le_rfl,hsu⟩) hx
  have htime : |p.2.1 - s| ≤ T * r ^ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hsp)]
    linarith
  have hexpfactor : Real.exp (K / r ^ 2*|p.2.1 - s|) ≤ Real.exp (K * T) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ K / r ^ 2 * (T * r ^ 2) := mul_le_mul_of_nonneg_left htime hphys
      _ = _ := hproduct
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (riemannianEDistOf_ne_top _ _ _)) hdist
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
  have hbound : (riemannianEDistOf (S.base.metric p.2.1) p.1 q.1).toReal < A' * r / 2 := by
    calc
      _ ≤ Real.exp (K / r ^ 2 * |p.2.1 - s|) *
          (riemannianEDistOf (S.base.metric s) p.1 q.1).toReal := hreal
      _ ≤ Real.exp (K * T) * (riemannianEDistOf (S.base.metric s) p.1 q.1).toReal :=
        mul_le_mul_of_nonneg_right hexpfactor ENNReal.toReal_nonneg
      _ < Real.exp (K * T) * (R * r / 2) := mul_lt_mul_of_pos_left hhalf (Real.exp_pos _)
      _ = _ := by
        dsimp only [R]
        rw [mul_div_assoc, ←mul_assoc, ←mul_assoc,
          mul_comm (Real.exp (K * T)), hcancel, one_mul]
        ring
  exact ⟨hsq,hqt,hbound.trans (by nlinarith [mul_pos hApos hr])⟩

/-- Compatibility specialization preserving the original threshold and public type. -/
theorem transportNeighborhood_subset_ordinaryNeighborhood
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b r A K Tm Tp A' : ℝ}
    (hr : 0 < r) (hA : 0 < A) (hK : 0 ≤ K) (hm : 0 ≤ Tm) (hp : 0 ≤ Tp)
    (hA' : ordinaryComparisonReverseThreshold (Module.finrank ℝ E) A K Tm Tp ≤ A')
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (kernel : KernelFunction M) (hkernel : IsEvolvingHeatKernel S.base.metric a b kernel)
    (p : SlabPoint M a b) (ha : a ≤ p.2.1 - Tm * r ^ 2)
    (hRic : ∀ q ∈ ordinaryNeighborhood S.base.metric p (A' * r) (Tm * r ^ 2) (Tp * r ^ 2),
      Real.sqrt (normSq0S (S.base.metric q.2.1) q.1 2 (S.ricciAt q.2.1 q.1)) ≤ K / r ^ 2) :
    transportNeighborhood S.base.metric kernel hkernel p (A * r) (Tm * r ^ 2) (Tp * r ^ 2) ⊆
      ordinaryNeighborhood S.base.metric p (A' * r) (Tm * r ^ 2) (Tp * r ^ 2) := by
  have hAlarge : A < A' := by
    have hh := (le_max_left (A + 1) (Real.exp (K * (Tm + Tp)) *
      (2 * A + 4 * localWorldlineUniformConstant (Module.finrank ℝ E) 1 K (Tm + Tp) + 4))).trans hA'
    linarith
  by_cases hT : 0 < Tm + Tp
  swap
  · have hm0 : Tm = 0 := by linarith
    have hp0 : Tp = 0 := by linarith
    subst Tm; subst Tp
    simp only [zero_mul,transportNeighborhood_zero_duration]
    rintro q ⟨he,hd⟩
    change p.2.1 - 0 ≤ q.2.1 ∧ q.2.1 ≤ p.2.1 + 0 ∧
      (riemannianEDistOf (S.base.metric p.2.1) p.1 q.1).toReal < A' * r
    exact ⟨by linarith,by linarith,hd.trans_le (mul_le_mul_of_nonneg_right hAlarge.le hr.le)⟩
  exact transportNeighborhood_subset_ordinaryNeighborhood_of_duration_cap
    S hS hr hA hK hm hp hT le_rfl
    hA' hslab hreg hg kernel hkernel p ha hRic

end RicciFlow.Bamler.Transport
universe u v w
namespace RicciFlow.Bamler.Transport
/-- Full repaired Corollary9.6: one threshold, chosen before every geometry,
flow, supplied kernel and scale, gives both neighborhood comparisons. -/
theorem exists_ordinary_transport_neighborhood_threshold :
  ∀ n : ℕ, 0 < n →
  ∀ α A K Tm Tp : ℝ, 0 < α → α ≤ A → 0 ≤ K → 0 ≤ Tm → 0 ≤ Tp →
  ∃ A₀ : ℝ, 0 < A₀ ∧
  ∀ A' : ℝ, A₀ ≤ A' →
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [PreconnectedSpace M],
    Module.finrank ℝ E = n →
  ∀ {a b : ℝ} {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D),
    IsSolutionOn S →
    Icc a b ⊆ D.carrier →
    Ioo a b ⊆ D.regular →
    MetricFamilyLocallySmoothOn S.base.metric a b →
  ∀ (kernel : KernelFunction M) (hkernel : IsEvolvingHeatKernel S.base.metric a b kernel)
    (p : SlabPoint M a b) (r : ℝ), 0 < r → a ≤ p.2.1 - Tm * r ^ 2 →
    (((∀ q ∈ ordinaryNeighborhood S.base.metric p (A * r) (Tm * r ^ 2) (Tp * r ^ 2),
        Real.sqrt (normSq0S (S.base.metric q.2.1) q.1 2 (S.ricciAt q.2.1 q.1)) ≤ K / r ^ 2) ∨
      (∀ q ∈ transportNeighborhood S.base.metric kernel hkernel p
          (A' * r) (Tm * r ^ 2) (Tp * r ^ 2),
        Real.sqrt (normSq0S (S.base.metric q.2.1) q.1 2 (S.ricciAt q.2.1 q.1)) ≤ K / r ^ 2)) →
      ordinaryNeighborhood S.base.metric p (A * r) (Tm * r ^ 2) (Tp * r ^ 2) ⊆
        transportNeighborhood S.base.metric kernel hkernel p (A' * r) (Tm * r ^ 2) (Tp * r ^ 2)) ∧
    ((∀ q ∈ ordinaryNeighborhood S.base.metric p (A' * r) (Tm * r ^ 2) (Tp * r ^ 2),
        Real.sqrt (normSq0S (S.base.metric q.2.1) q.1 2 (S.ricciAt q.2.1 q.1)) ≤ K / r ^ 2) →
      transportNeighborhood S.base.metric kernel hkernel p (A * r) (Tm * r ^ 2) (Tp * r ^ 2) ⊆
        ordinaryNeighborhood S.base.metric p (A' * r) (Tm * r ^ 2) (Tp * r ^ 2)) := by
  intro n hn α A K Tm Tp hα hαA hK hm hp
  let F := ordinaryComparisonForwardThreshold n α A K Tm Tp
  let G := ordinaryComparisonReverseThreshold n A K Tm Tp
  refine ⟨max F G,?_,?_⟩
  · have hA := hα.trans_le hαA
    have hF : A + 1 ≤ F := le_max_left _ _
    exact (lt_of_lt_of_le (by linarith : 0 < A + 1) hF).trans_le (le_max_left _ _)
  · intro A' hA' E _ _ _ H _ I _ M _ _ _ _ _ _ hdim a b D S hS hslab hreg hg
      kernel hkernel p r hr ha
    let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; exact Nat.ne_of_gt hn⟩
    constructor
    · intro hRic
      exact ordinaryNeighborhood_subset_transportNeighborhood S hS hr hα hαA hK hm hp
        (by simpa only [hdim] using (le_max_left F G).trans hA')
        hslab hreg hg kernel hkernel p ha hRic
    · intro hRic
      exact transportNeighborhood_subset_ordinaryNeighborhood S hS hr (hα.trans_le hαA) hK hm hp
        (by simpa only [hdim] using (le_max_right F G).trans hA')
        hslab hreg hg kernel hkernel p ha hRic
end RicciFlow.Bamler.Transport
