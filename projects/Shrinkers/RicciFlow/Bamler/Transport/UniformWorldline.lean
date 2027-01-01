/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.KernelLocation
import RicciFlow.Analysis.Heat.Evolving.TransportDistance
import RicciFlow.Geometry.Flow.RicciFlow.LocalDistortion

/-!
# Uniform physical-scale worldline bounds for variable time durations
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
/-- A coefficient uniform over all available time gaps at most T*r^2. -/
def localWorldlineUniformConstant (n : ℕ) (α K T : ℝ) : ℝ :=
  localKernelLocationConstant n (Real.exp (-(K*T))*α/Real.sqrt T) (K*T) * Real.sqrt T
/-- The uniform coefficient is positive for positive radius ratio and duration. -/
theorem localWorldlineUniformConstant_pos (n : ℕ) {α K T : ℝ}
    (hα : 0 < α) (hT : 0 < T) : 0 < localWorldlineUniformConstant n α K T := by
  apply mul_pos
  · exact localKernelLocationConstant_pos n
      (div_pos (mul_pos (Real.exp_pos _) hα) (Real.sqrt_pos.mpr hT))
  · exact Real.sqrt_pos.mpr hT
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Uniform physical-scale control for every later time in the controlled slab,
including zero duration, with one ambient supplied kernel. -/
theorem kernel_worldline_moment_le_uniform
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a₀ b₀ a b t₀ r α K T : ℝ} (hr : 0 < r) (hα : 0 < α)
    (hK : 0 ≤ K) (hT : 0 < T)
    (hslab : Icc a₀ b₀ ⊆ D.carrier) (hreg : Ioo a₀ b₀ ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a₀ b₀)
    (ha : a₀ ≤ a) (hb : b ≤ b₀) (ht₀ : t₀ ∈ Icc a b) (hgap : b - a ≤ T * r ^ 2)
    (O : M)
    (hRic : ∀ s ∈ Icc a b, ∀ y : M,
      riemannianEDistOf (S.base.metric t₀) O y < ENNReal.ofReal (α*r) →
        Real.sqrt (normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤ K/r^2)
    (kernel : KernelFunction M) (hkernel : IsEvolvingHeatKernel S.base.metric a₀ b₀ kernel)
    (t : ℝ) (ht : t ∈ Icc a b) :
    (riemannianWassersteinOne (S.base.metric a)
      (conjugateKernelProbability S.base.metric kernel hkernel ha ht.1 (ht.2.trans hb) O)
      (Measure.dirac O).toProbabilityMeasure).toReal ≤
      localWorldlineUniformConstant (Module.finrank ℝ E) α K T * r := by
  let β := Real.exp (-(K*T))*α/Real.sqrt T
  have hβ : 0 < β := div_pos (mul_pos (Real.exp_pos _) hα) (Real.sqrt_pos.mpr hT)
  have hC := localKernelLocationConstant_pos (Module.finrank ℝ E) (K := K*T) hβ
  rcases ht.1.eq_or_lt with he|he
  · subst t
    simp only [conjugateKernelProbability_self,riemannianWassersteinOne_dirac_dirac,
      riemannianEDistOf_self,ENNReal.toReal_zero]
    exact (mul_pos (localWorldlineUniformConstant_pos (Module.finrank ℝ E) hα hT) hr).le
  let ρ := Real.sqrt (t-a)
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (sub_pos.mpr he)
  have hsq : ρ^2 = t-a := Real.sq_sqrt (sub_nonneg.mpr ht.1)
  have hea : t-ρ^2 = a := by linarith
  have hρbound : ρ ≤ Real.sqrt T*r := by
    calc
      _ ≤ Real.sqrt (T*r^2) := Real.sqrt_le_sqrt (by linarith [ht.2])
      _ = _ := by rw [Real.sqrt_mul hT.le,Real.sqrt_sq_eq_abs,abs_of_pos hr]
  have hβradius : β*ρ ≤ Real.exp (-(K*T))*(α*r) := by
    calc
      _ ≤ β*(Real.sqrt T*r) := mul_le_mul_of_nonneg_left hρbound hβ.le
      _ = _ := by
        dsimp only [β]
        field_simp
  have hphys : 0 ≤ K/r^2 := div_nonneg hK (sq_nonneg r)
  have hproduct : K/r^2*(T*r^2) = K*T := by field_simp
  have hsup : Real.timeDisplacementSup a b t₀ ≤ T*r^2 := by
    rw [Real.timeDisplacementSup_eq_max (ht₀.1.trans ht₀.2),
      abs_of_nonpos (sub_nonpos.mpr ht₀.1),abs_of_nonneg (sub_nonneg.mpr ht₀.2)]
    apply max_le <;> linarith [ht₀.1,ht₀.2]
  have hfactor : Real.exp (-(K*T))*(α*r) ≤
      Real.exp (-(K/r^2*Real.timeDisplacementSup a b t₀))*(α*r) := by
    have h := mul_le_mul_of_nonneg_left hsup hphys
    rw [hproduct] at h
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg h)) (mul_pos hα hr).le
  have hcontain := ball_subset_of_local_ricci_norm S hS hphys O
    (fun s hs => hslab ⟨ha.trans hs.1,hs.2.trans hb⟩)
    (fun s hs => hreg ⟨ha.trans_lt hs.1,hs.2.trans_le hb⟩) hRic ht ht₀
  have hscale : K/r^2 ≤ (K*T)/ρ^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hρ)).mpr
    calc
      _ ≤ K/r^2*(T*r^2) :=
        mul_le_mul_of_nonneg_left (by rw [hsq]; linarith [ht.2]) hphys
      _ = _ := hproduct
  have hRic' : ∀ s ∈ Icc (t-ρ^2) t, ∀ y : M,
      riemannianEDistOf (S.base.metric t) O y < ENNReal.ofReal (β*ρ) →
        Real.sqrt (normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤ (K*T)/ρ^2 := by
    intro s hs y hy
    have hs' : s ∈ Icc a b := by rw [hea] at hs; exact ⟨hs.1,hs.2.trans ht.2⟩
    apply (hRic s hs' y ?_).trans hscale
    apply hcontain
    exact hy.trans_le (ENNReal.ofReal_le_ofReal (hβradius.trans hfactor))
  have h := kernel_worldline_moment_le_on_subinterval S hS hρ hβ (mul_nonneg hK hT.le)
    hslab hreg hg (by rw [hea]; exact ha) (ht.2.trans hb) O hRic' kernel hkernel
  simp only [hea] at h
  apply h.trans
  have hm := mul_le_mul_of_nonneg_left hρbound hC.le
  simpa only [localWorldlineUniformConstant,β,mul_assoc] using hm
end RicciFlow.Bamler.Transport
