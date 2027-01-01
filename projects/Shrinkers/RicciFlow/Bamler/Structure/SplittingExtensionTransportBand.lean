/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostSelfsimilar
import RicciFlow.Bamler.Transport.Neighborhoods
import RicciFlow.Analysis.Heat.Evolving.KernelConnected

/-! # Actual transport radial bands lie in the original splitting domain -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


omit [I.Boundaryless] in
/-- The actual time component of transport-ball membership places the radial
band inside the original splitting band and solution carrier, strictly before
both poles. The target tolerance is positive by the original selfsimilar data. -/
theorem IsAlmostSelfsimilar.transport_radial_band_domains
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b δ r A ε ℓ ζ : ℝ} {p₀ p₁ : SlabPoint M a b}
    (hss : IsAlmostSelfsimilar S K p₀.2.1 δ r p₀.1)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ha : a ≤ splittingStart p₀.2.1 δ r)
    (hℓ : ℓ ∈ Ioc (0 : ℝ) 1) (hζ : ζ ∈ Ioo (0 : ℝ) 1)
    (hcap : δ ≤ min ε ((A ^ 2 + 1)⁻¹))
    (hbefore : p₁.2.1 ≤ p₀.2.1 - ε * r ^ 2) :
    let ho := splitting_time_order (T := p₀.2.1) hss.epsilon_pos hss.epsilon_lt_one hss.radius_pos
    letI : PreconnectedSpace M :=
      hK.preconnectedSpace ((ha.trans_lt (ho.1.trans ho.2)).trans_le p₀.2.2.2)
    p₁ ∈ transportBall S.base.metric K hK p₀ (A * r) →
    let s := p₁.2.1 - (ℓ * r) ^ 2
    let d := p₁.2.1 - ζ * (ℓ * r) ^ 2
    s < d ∧
      Icc s d ⊆ Icc (splittingStart p₀.2.1 δ r) (splittingEnd p₀.2.1 δ r) ∧
      a ≤ s ∧ d < p₁.2.1 ∧ d < p₀.2.1 ∧ Icc s d ⊆ J.carrier := by
  classical
  dsimp only
  intro hmem
  let T := p₀.2.1
  let U := p₁.2.1
  let L := ℓ * r
  let s := U - L ^ 2
  let d := U - ζ * L ^ 2
  have hr := hss.radius_pos
  have hδ := hss.epsilon_pos
  have hδε : δ ≤ ε := hcap.trans (min_le_left _ _)
  have hε : 0 < ε := hδ.trans_le hδε
  have ho := splitting_time_order (T := T) hδ hss.epsilon_lt_one hr
  let : PreconnectedSpace M :=
    hK.preconnectedSpace ((ha.trans_lt (ho.1.trans ho.2)).trans_le p₀.2.2.2)
  obtain ⟨_, _, hwU, _, _⟩ := hmem
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos (mul_pos hℓ.1 hr)
  have hℓsq : ℓ ^ 2 ≤ 1 := by nlinarith only [hℓ.1, hℓ.2]
  have horder : U ≤ T := hbefore.trans
    (sub_le_self _ (mul_nonneg hε.le (sq_nonneg r)))
  have hsd : s < d := sub_lt_sub_left (mul_lt_of_lt_one_left hL2 hζ.2) U
  have hsub : Icc s d ⊆ Icc (splittingStart T δ r) (splittingEnd T δ r) := by
    have hinv : A ^ 2 + 1 ≤ δ⁻¹ := by
      simpa only [inv_inv] using inv_anti₀ hδ (hcap.trans (min_le_right _ _))
    have hleft : T - A ^ 2 * r ^ 2 ≤ U := by simpa only [mul_pow] using hwU
    apply Icc_subset_Icc
    · have hh := mul_le_mul_of_nonneg_right hinv (sq_nonneg r)
      have hl := mul_le_of_le_one_left (sq_nonneg r) hℓsq
      dsimp only [splittingStart, s, L]
      rw [mul_pow]
      nlinarith only [hh, hl, hleft]
    · have he := mul_le_mul_of_nonneg_right hδε (sq_nonneg r)
      have hd := mul_nonneg hζ.1.le (sq_nonneg L)
      dsimp only [splittingEnd, d]
      linarith only [he, hbefore, hd]
  have has : a ≤ s := ha.trans (hsub (left_mem_Icc.mpr hsd.le)).1
  have hdU : d < U := sub_lt_self U (mul_pos hζ.1 hL2)
  have hdT : d < T := hdU.trans_le horder
  have hcarrier : Icc s d ⊆ J.carrier := fun t ht =>
    hss.time_domain ⟨(hsub ht).1, ((hsub ht).2.trans ho.2.le)⟩
  exact ⟨hsd, hsub, has, hdU, hdT, hcarrier⟩

end RicciFlow.Bamler.Structure
