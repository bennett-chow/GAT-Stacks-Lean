import IndexTheory.Index.H2GraphMollifier
import Mathlib.MeasureTheory.Function.L2Space
import IndexTheory.Index.ScalarPrincipalCutoff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace IndexTheory.Index.C2GraphContinuity
open Set Filter MeasureTheory CoefficientExtension CompactCoefficientLpLimit
open scoped ContDiff Topology ENNReal InnerProductSpace
variable {d : ℕ} {F T : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The actual squared-norm integral is the square of the ordinary L2 norm. -/
theorem integral_norm_sq_toLp (u : E → F) (hu : MemLp u 2 volume) :
    (∫ x, ‖u x‖^2) = ‖hu.toLp u‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

/-- L2 convergence implies convergence of the genuine energy integrals. -/
theorem tendsto_integral_norm_sq {l : Filter T} {u : T → E → F} {u₀ : E → F}
    (hu : ∀ t, MemLp (u t) 2 volume) (hu₀ : MemLp u₀ 2 volume)
    (hlim : Tendsto (fun t => eLpNorm (u t-u₀) 2 volume) l (𝓝 0)) :
    Tendsto (fun t => ∫ x, ‖u t x‖^2) l (𝓝 (∫ x, ‖u₀ x‖^2)) := by
  have hl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu u₀ hu₀).mpr hlim
  simpa only [← integral_norm_sq_toLp] using hl.norm.pow 2

/-- Eventual L2 membership suffices; no artificial regularity is required at
parameter values outside the limiting filter. -/
theorem tendsto_integral_norm_sq_eventually {l : Filter T} {u : T → E → F} {u₀ : E → F}
    (hu : ∀ᶠ t in l, MemLp (u t) 2 volume) (hu₀ : MemLp u₀ 2 volume)
    (hlim : Tendsto (fun t => eLpNorm (u t-u₀) 2 volume) l (𝓝 0)) :
    Tendsto (fun t => ∫ x, ‖u t x‖^2) l (𝓝 (∫ x, ‖u₀ x‖^2)) := by
  classical
  let v (t : T) := if MemLp (u t) 2 volume then u t else u₀
  have hv (t : T) : MemLp (v t) 2 volume := by
    by_cases h : MemLp (u t) 2 volume
    · simpa only [v, ite_eq_left h] using h
    · simpa only [v, ite_eq_right h] using hu₀
  have he : v =ᶠ[l] u := hu.mono fun t ht => by simp only [v, ht, ite_true]
  have hl : Tendsto (fun t => eLpNorm (v t-u₀) 2 volume) l (𝓝 0) :=
    hlim.congr' (he.symm.mono fun t ht => congrArg (fun w => eLpNorm (w-u₀) 2 volume) ht)
  exact (tendsto_integral_norm_sq hv hu₀ hl).congr'
    (he.mono fun t ht => congrArg (fun w => ∫ x, ‖w x‖^2) ht)

/-- A locally smooth scalar coefficient preserves L2 convergence on the same
compact support. Its compact extension is used only to prove the estimate;
the conclusion retains the original total coefficient. -/
theorem tendsto_supported_coefficient {K Ω : Set E}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (a : E → ℝ) (ha : ContDiffOn ℝ ∞ a Ω)
    {l : Filter T} {u : T → E → F} {u₀ : E → F}
    (hu : ∀ᶠ t in l, MemLp (u t) 2 volume ∧ tsupport (u t) ⊆ K)
    (hu₀ : MemLp u₀ 2 volume) (hs₀ : tsupport u₀ ⊆ K)
    (hlim : Tendsto (fun t => eLpNorm (u t-u₀) 2 volume) l (𝓝 0)) :
    Tendsto (fun t => eLpNorm (fun x => a x • u t x-a x • u₀ x) 2 volume) l (𝓝 0) := by
  let A : E → F →L[ℝ] F := fun x =>
    compactExtension hK hΩ hKΩ a x • ContinuousLinearMap.id ℝ F
  have hA : Continuous A :=
    (contDiff_compactExtension hK hΩ hKΩ ha).continuous.smul continuous_const
  have hAc : HasCompactSupport A := (hasCompactSupport_compactExtension hK hΩ hKΩ a).smul_right
  have he (v : E → F) (hv : tsupport v ⊆ K) (x : E) : A x (v x)=a x • v x := by
    by_cases hx : x ∈ K
    · have hh := (compactExtension_eventuallyEq hK hΩ hKΩ a).self_of_nhdsSet hx
      simp only [A,hh,smul_apply,ContinuousLinearMap.id_apply]
    · have hz : v x=0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hv h))
      simp only [hz,map_zero,smul_zero]
  have h := tendsto_eLpNorm_compact_coefficient_apply hA hAc
    (hu.mono fun t ht => (ht.1.sub hu₀).aestronglyMeasurable) hlim
  apply h.congr'
  filter_upwards [hu] with t ht
  simp_rw [he (u t) ht.2,he u₀ hs₀]

omit [InnerProductSpace ℝ F] in
/-- Finite sums preserve L2 convergence along the same filter. -/
theorem tendsto_finite_sum {κ : Type*} [Fintype κ] {l : Filter T}
    {u : T → κ → E → F} {u₀ : κ → E → F}
    (hlim : ∀ k, Tendsto (fun t => eLpNorm (u t k-u₀ k) 2 volume) l (𝓝 0)) :
    Tendsto (fun t => eLpNorm (fun x => (∑ k, u t k x)-(∑ k, u₀ k x)) 2 volume) l (𝓝 0) := by
  have hsum : Tendsto (fun t => ∑ k, eLpNorm (u t k-u₀ k) 2 volume) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun k _ => hlim k)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le)
  apply Eventually.of_forall
  intro t
  simp_rw [← Finset.sum_sub_distrib]
  simpa only [Finset.sum_fn, Pi.sub_apply] using
    (eLpNorm_sum_le (μ := (volume : Measure E)) (p := 2)
      (f := fun k => u t k-u₀ k) (s := Finset.univ) (by norm_num))

/-- Each original locally smooth coefficient times a compact continuous input
is an ordinary L2 function; no norm bound is added as a hypothesis. -/
theorem memLp_supported_coefficient {K Ω : Set E}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (a : E → ℝ) (ha : ContDiffOn ℝ ∞ a Ω)
    (u : E → F) (hu : Continuous u) (hs : tsupport u ⊆ K) :
    MemLp (fun x => a x • u x) 2 volume := by
  have he : (fun x => a x • u x) = fun x => compactExtension hK hΩ hKΩ a x • u x := by
    funext x
    by_cases hx : x ∈ K
    · rw [(compactExtension_eventuallyEq hK hΩ hKΩ a).self_of_nhdsSet hx]
    · have hz : u x=0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
      simp only [hz,smul_zero]
  rw [he]
  exact ((contDiff_compactExtension hK hΩ hKΩ ha).continuous.smul hu).memLp_of_hasCompactSupport
    ((hasCompactSupport_compactExtension hK hΩ hKΩ a).smul_right)

/-- The squared energy of a finite differential expression is continuous
under simultaneous L2 convergence of its supported jets. The original
locally smooth coefficient fields and literal volume remain in the result. -/
theorem tendsto_finite_coefficient_energy {κ : Type*} [Fintype κ]
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (a : κ → E → ℝ) (ha : ∀ k, ContDiffOn ℝ ∞ (a k) Ω)
    {l : Filter T} {u : T → κ → E → F} {u₀ : κ → E → F}
    (hu : ∀ᶠ t in l, ∀ k, Continuous (u t k) ∧ tsupport (u t k) ⊆ K)
    (hu₀ : ∀ k, Continuous (u₀ k) ∧ tsupport (u₀ k) ⊆ K)
    (hlim : ∀ k, Tendsto (fun t => eLpNorm (u t k-u₀ k) 2 volume) l (𝓝 0)) :
    Tendsto (fun t => ∫ x, ‖∑ k, a k x • u t k x‖^2) l
      (𝓝 (∫ x, ‖∑ k, a k x • u₀ k x‖^2)) := by
  have hv₀ (k : κ) : MemLp (u₀ k) 2 volume :=
    (hu₀ k).1.memLp_of_hasCompactSupport
      (hK.of_isClosed_subset (isClosed_tsupport _) (hu₀ k).2)
  have hv : ∀ᶠ t in l, ∀ k, MemLp (u t k) 2 volume ∧ tsupport (u t k) ⊆ K := by
    filter_upwards [hu] with t ht k
    exact ⟨(ht k).1.memLp_of_hasCompactSupport
      (hK.of_isClosed_subset (isClosed_tsupport _) (ht k).2),(ht k).2⟩
  apply tendsto_integral_norm_sq_eventually
  · filter_upwards [hu] with t ht
    exact memLp_finsetSum Finset.univ (fun k _ =>
      memLp_supported_coefficient hK hΩ hKΩ (a k) (ha k) (u t k) (ht k).1 (ht k).2)
  · exact memLp_finsetSum Finset.univ (fun k _ =>
      memLp_supported_coefficient hK hΩ hKΩ (a k) (ha k) (u₀ k) (hu₀ k).1 (hu₀ k).2)
  · exact tendsto_finite_sum fun k => tendsto_supported_coefficient hK hΩ hKΩ
      (a k) (ha k) (hv.mono fun t ht => ht k) (hv₀ k) (hu₀ k).2 (hlim k)

/-- Energy continuity for the actual variable-Gram scalar principal operator,
with inner direction j and outer direction i exactly as in its definition. -/
theorem tendsto_principal_energy {K Ω : Set E}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (G : E → Fin d → Fin d → ℝ) (e : Fin d → E)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) Ω)
    {l : Filter T} {u : T → E → F} {u₀ : E → F}
    (hu : ∀ᶠ t in l, ContDiff ℝ 2 (u t) ∧ tsupport (u t) ⊆ K)
    (hu₀ : ContDiff ℝ 2 u₀) (hs₀ : tsupport u₀ ⊆ K)
    (hlim : ∀ i j, Tendsto (fun t => eLpNorm
      (fun x => fderiv ℝ (fun y => fderiv ℝ (u t) y (e j)) x (e i) -
        fderiv ℝ (fun y => fderiv ℝ u₀ y (e j)) x (e i)) 2 volume) l (𝓝 0)) :
    Tendsto (fun t => ∫ x, ‖ScalarPrincipalCutoff.principal G e (u t) x‖^2) l
      (𝓝 (∫ x, ‖ScalarPrincipalCutoff.principal G e u₀ x‖^2)) := by
  have hj (v : E → F) (hv : ContDiff ℝ 2 v) (hs : tsupport v ⊆ K) (i j : Fin d) :
      Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ v y (e j)) x (e i)) ∧
      tsupport (fun x => fderiv ℝ (fun y => fderiv ℝ v y (e j)) x (e i)) ⊆ K := by
    have hfirst : ContDiff ℝ 1 (fun y => fderiv ℝ v y (e j)) :=
      (hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact ⟨(hfirst.continuous_fderiv (by simp)).clm_apply continuous_const,
      (tsupport_fderiv_apply_subset ℝ (e i)).trans ((tsupport_fderiv_apply_subset ℝ (e j)).trans hs)⟩
  have h := tendsto_finite_coefficient_energy (κ := Fin d × Fin d) hK hΩ hKΩ
    (fun ij x => G x ij.1 ij.2) (fun ij => hG ij.1 ij.2)
    (u := fun t ij x => fderiv ℝ (fun y => fderiv ℝ (u t) y (e ij.2)) x (e ij.1))
    (u₀ := fun ij x => fderiv ℝ (fun y => fderiv ℝ u₀ y (e ij.2)) x (e ij.1))
    (hu.mono fun t ht ij => hj (u t) ht.1 ht.2 ij.1 ij.2)
    (fun ij => hj u₀ hu₀ hs₀ ij.1 ij.2) (fun ij => hlim ij.1 ij.2)
  simpa only [Fintype.sum_prod_type, ScalarPrincipalCutoff.principal] using h

end IndexTheory.Index.C2GraphContinuity
#lint- only unusedArguments simpNF synTaut
