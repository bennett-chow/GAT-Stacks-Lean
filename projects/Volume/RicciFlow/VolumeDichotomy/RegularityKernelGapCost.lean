/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityKernelGapDensity
import RicciFlow.VolumeDichotomy.RegularityKernelGapIntegral

/-! # A single fixed-volume energy cost for all good gaps in a compact band -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Convert a compact pointwise residual estimate into an integral against
the actual moving density. The energy only needs to be integrable on K. -/
theorem compact_density_integral_le_energy_cost
    (g₀ g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {K : Set M} (hK : IsCompact K)
    {k F e : M → ℝ} (hk : Continuous k) (hF : Continuous F) (hFn : ∀ x, 0 ≤ F x)
    (hz : ∀ x ∉ K, F x = 0) {m B A D : ℝ} (hB : 0 ≤ B)
    (hd : ∀ x ∈ K, k x * riemannianVolumeDensity g₀ g x ∈ Icc m B)
    (hi : IntegrableOn e K (riemannianVolumeMeasure 𝓘(ℝ, E) M g₀))
    (hbound : ∀ x ∈ K, F x ≤ A * e x + D) :
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g₀
    (∫ x, k x*F x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) ≤
      B*(A*(∫ x in K, e x ∂μ)+D*μ.real K) := by
  intro μ
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have he := (compact_density_integral_bounds g₀ g hK hk hF hFn hz hd).2
  simp_rw [mul_comm (k _) (F _)]
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ hB
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hconst : IntegrableOn (fun _ : M => D) K μ := integrableOn_const hK.measure_lt_top.ne
  calc
    _ ≤ ∫ x in K, A * e x + D ∂μ := setIntegral_mono_on (hF.continuousOn.integrableOn_compact hK)
      ((hi.const_mul A).add hconst) hK.measurableSet hbound
    _ = _ := by
      rw [integral_add (hi.const_mul A) hconst,integral_const_mul,setIntegral_const]
      change _ + μ.real K * D = _ + D * μ.real K
      rw [mul_comm (μ.real K) D]

/-- Integrating the Kato inequality between the two actual endpoint
slices costs only an integral over that gap of the same fixed-volume
energy function. Constants m,B can be chosen on the enclosing slab. -/
theorem IsConjugateFundamentalDensity.compact_heat_gap_increment_of_energy_cost
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l h a b : ℝ} {p : M}
    {k : ℝ → M → ℝ} (H : IsConjugateFundamentalDensity G l h p k)
    (hla : l < a) (hbh : b < h) (hab : a ≤ b) (hflow : IsRicciFlowOn G (Icc a b))
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M) {K : Set M} (hK : IsCompact K)
    (v : ℝ → M → ℝ) (hv : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry v) (Ioo a b ×ˢ univ))
    (hvs : ∀ t ∈ Icc a b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (v t))
    (ht : ∀ x ∈ K, ContinuousOn (fun t => v t x) (Icc a b))
    (hz : ∀ t ∈ Icc a b, ∀ x ∉ K, v t x = 0) {V : ℝ}
    (hb : ∀ t ∈ Icc a b, ∀ x ∈ K, |v t x| ≤ V)
    {m B A D : ℝ} (hm : 0 < m) (hB : 0 ≤ B)
    (hd : ∀ t ∈ Icc a b, ∀ x ∈ K, k t x * riemannianVolumeDensity g₀ (G t) x ∈ Icc m B)
    (e : ℝ → M → ℝ) (hes : ∀ t ∈ Ioo a b, IntegrableOn (e t) K
      (riemannianVolumeMeasure 𝓘(ℝ, E) M g₀))
    (he : IntegrableOn (fun t => ∫ x in K, e t x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g₀)
      (Icc a b))
    (hres : ∀ t ∈ Ioo a b, ∀ x ∈ K,
      |deriv (fun s => v s x) t - laplacian (LeviCivita (G t)) (G t) (v t) x| +
        |laplacian (LeviCivita (G t)) (G t) (v a) x| ≤ A * e t x + D) :
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g₀
    (∫ x, |v b x-v a x| ∂μ) ≤
      ∫ t in a..b, (B/m)*(A*(∫ x in K, e t x ∂μ)+D*μ.real K) := by
  intro μ
  let C := fun t => A*(∫ x in K, e t x ∂μ)+D*μ.real K
  have hi : IntegrableOn C (Icc a b) := (he.const_mul A).add
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have haJ : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hbJ : b ∈ Icc a b := ⟨hab,le_rfl⟩
  have hfund (t : ℝ) (ht : t ∈ Icc a b) : t ∈ Ioo l h := ⟨hla.trans_le ht.1,ht.2.trans_lt hbh⟩
  let L := fun t s => laplacian (LeviCivita (G t)) (G t) (v s)
  have hcost (t : ℝ) (hj : t ∈ Ioo a b) := by
    let F := fun x => |deriv (fun s => v s x) t-L t t x|+|L t a x|
    have hiJ := Ioo_subset_Icc_self hj
    have hc : Continuous F := ((regularity_heat_gap_time_derivative_smooth hv hj).continuous.sub
      (contMDiff_laplacian_leviCivita (G t) (hvs t hiJ)).continuous).abs.add
        (contMDiff_laplacian_leviCivita (G t) (hvs a haJ)).continuous.abs
    have h0 (x : M) (hx : x ∉ K) : F x = 0 := by
      have ht0 : (fun s => v s x) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hj] with s hs
        exact hz s (Ioo_subset_Icc_self hs) x hx
      have hl0 (s : ℝ) (hs : s ∈ Icc a b) : L t s x = 0 := by
        have hh : v s =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
          exact hz s hs y hy
        exact (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (G t)) (G t) hh).1
      simp only [F,ht0.deriv_eq,deriv_const,hl0 t hiJ,hl0 a haJ,sub_zero,abs_zero,add_zero]
    exact compact_density_integral_le_energy_cost g₀ (G t) hK
      (H.continuous_slice (hfund t hiJ)) hc (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
      h0 hB (hd t hiJ) (hes t hj) (hres t hj)
  have hKato := H.compact_heat_gap_absolute_increment_le hla hbh hab hflow v hv (hvs a haJ)
    (fun s hs => (hvs s hs).continuous) hK ht hz hb (fun t => B*C t) (hi.const_mul B) hcost
  have hlow := (compact_density_integral_bounds g₀ (G b) hK (H.continuous_slice (hfund b hbJ))
    (((hvs b hbJ).continuous.sub (hvs a haJ).continuous).abs) (fun _ => abs_nonneg _)
    (fun x hx => by simp [hz b hbJ x hx,hz a haJ x hx]) (hd b hbJ)).1
  have hh := hlow.trans hKato
  rw [intervalIntegral.integral_const_mul] at hh
  change _ ≤ ∫ t in a..b, (B/m)*C t
  rw [intervalIntegral.integral_const_mul,div_mul_eq_mul_div,le_div_iff₀ hm]
  simpa only [μ, Pi.sub_apply, mul_comm m] using hh

end RicciFlow.VolumeDichotomy
