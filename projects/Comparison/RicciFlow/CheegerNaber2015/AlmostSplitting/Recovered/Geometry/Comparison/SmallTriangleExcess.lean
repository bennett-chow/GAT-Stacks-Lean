/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.TriangleExcessSupport
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.ExponentialAnnularSupport
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.RicciBoundLimit
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Analysis.Elliptic.StrictLowerSupportComparison

/-! Local small-excess propagation from actual remote poles. -/
noncomputable section
universe uE uH uM
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian.VolumeComparison Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

private theorem annular_comparison [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (x : M)
    {a : ℝ} {u : M → ℝ} {G : ℝ → ℝ}
    (hu : Continuous u) (hG : Continuous G)
    (hboundary : ∀ y, ((riemannianEDistOf g x y).toReal = a ∨
      (riemannianEDistOf g x y).toReal = 2) → G ((riemannianEDistOf g x y).toReal) ≤ u y)
    (hsupport : ∀ y, a < (riemannianEDistOf g x y).toReal →
      (riemannianEDistOf g x y).toReal < 2 →
      ∃ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ y ∧
        ψ y = G ((riemannianEDistOf g x y).toReal) - u y ∧
        (∀ᶠ z in 𝓝 y, ψ z ≤ G ((riemannianEDistOf g x z).toReal) - u z) ∧
        0 < laplacian (LeviCivita g) g ψ y) :
    ∀ y, a ≤ (riemannianEDistOf g x y).toReal →
      (riemannianEDistOf g x y).toReal ≤ 2 → G ((riemannianEDistOf g x y).toReal) ≤ u y := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let d := fun y => (riemannianEDistOf g x y).toReal
  have hd : Continuous d := continuous_const.dist continuous_id
  let K := riemannianClosedBallOf g x 2 ∩ {y | a ≤ d y}
  let U := {y | a < d y ∧ d y < 2}
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : T2Space (TangentBundle I M) := inferInstance
  have hK : IsCompact K := (hg.closedEBall_isCompact x 2).inter_right
    (isClosed_le continuous_const hd)
  have hU : IsOpen U := (isOpen_lt continuous_const hd).inter (isOpen_lt hd continuous_const)
  have hUK : U ⊆ K := by
    intro y hy
    refine ⟨?_, hy.1.le⟩
    exact (ENNReal.le_ofReal_iff_toReal_le
      (riemannianEDistOf_ne_top g x y) (by norm_num)).mpr hy.2.le
  have hb : ∀ y ∈ K \ U, G (d y) - u y ≤ (0 : ℝ) := by
    intro y hy
    have hlow : a ≤ d y := hy.1.2
    have hhigh : d y ≤ 2 := ENNReal.toReal_le_of_le_ofReal (by norm_num) hy.1.1
    have hedge : d y = a ∨ d y = 2 := by
      by_contra hn
      apply hy.2
      push Not at hn
      exact ⟨lt_of_le_of_ne hlow hn.1.symm, lt_of_le_of_ne hhigh hn.2⟩
    exact sub_nonpos.mpr (hboundary y hedge)
  have hh := le_on_compact_of_strict_laplacian_lower_supports g hK hU hUK
    ((hG.comp hd).sub hu).continuousOn continuousOn_const contMDiffOn_const hb
    (by
      intro y hy
      obtain ⟨ψ, hψ, heq, hle, hlap⟩ := hsupport y hy.1 hy.2
      exact ⟨ψ, hψ, heq, hle, by simpa only [laplacian_const] using hlap⟩)
  intro y hlow hhigh
  have hy : y ∈ K := ⟨(ENNReal.le_ofReal_iff_toReal_le
    (riemannianEDistOf_ne_top g x y) (by norm_num)).mpr hhigh, hlow⟩
  exact sub_nonpos.mp (hh y hy)

private theorem excess_point_le
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o p₁ p₂ : M)
    {a τ L : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 4) (hτ : 0 ≤ τ)
    (hτa : τ ≤ a) (hτ1 : τ ≤ 1) (hL : 6 ≤ L)
    (hfar₁ : L ≤ (riemannianEDistOf g o p₁).toReal)
    (hfar₂ : L ≤ (riemannianEDistOf g o p₂).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * L))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-τ))) :
    let m : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
    let C := 2 * m / a + m
    let A := C + 1
    let S := 3 - a
    let Φ := annularExponentialProfile A S
    let δ := A * Real.exp (-A * S) / (Real.exp (-A) - Real.exp (-A * S))
    let e := fun y => (riemannianEDistOf g p₁ y).toReal +
      (riemannianEDistOf g p₂ y).toReal - (riemannianEDistOf g p₁ p₂).toReal
    τ < 2 * a * Φ (2 - a) →
      8 * m / (L - 3) + 2 * m * Real.sqrt τ < 2 * a * δ →
      e o ≤ τ → ∀ x, (riemannianEDistOf g o x).toReal ≤ 1 → e x ≤ 4 * a := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  have hd (y z : M) : (riemannianEDistOf g y z).toReal = dist y z := rfl
  let m : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  let C := 2 * m / a + m
  let A := C + 1
  let S := 3 - a
  let Φ := annularExponentialProfile A S
  let δ := A * Real.exp (-A * S) / (Real.exp (-A) - Real.exp (-A * S))
  let e := fun y => dist p₁ y + dist p₂ y - dist p₁ p₂
  let G := fun t => 2 * a * Φ (t - a + 1)
  change τ < 2 * a * Φ (2 - a) → 8 * m / (L - 3) + 2 * m * Real.sqrt τ < 2 * a * δ →
    e o ≤ τ → ∀ x, dist o x ≤ 1 → e x ≤ 4 * a
  intro hτΦ hsmall hbase x hx
  have hτG : τ < G 1 := by
    simpa only [G, show (1 : ℝ) - a + 1 = 2 - a by ring] using hτΦ
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hS : 1 < S := by dsimp only [S]; linarith
  have hAeq : 3 * (C / 3) + 1 = A := by dsimp only [A]; ring
  have hprop := annular_exponential_profile_properties (m := C / 3)
    (div_nonneg hC (by norm_num)) hS
  rw [hAeq] at hprop
  obtain ⟨_, hΦ, hmono, hone, hzero, _, _⟩ := hprop
  have hG : Continuous G := continuous_const.mul
    (hΦ.continuous.comp ((continuous_id.sub continuous_const).add continuous_const))
  have hGa : G a = 2 * a := by simp only [G, Φ, sub_self, zero_add, hone, mul_one]
  have hG2 : G 2 = 0 := by
    have heq : (2 : ℝ) - a + 1 = S := by dsimp only [S]; ring
    simp only [G, Φ, heq, hzero, mul_zero]
  have hGmono : Antitone G := by
    intro s t hst
    exact mul_le_mul_of_nonneg_left (hmono (by linarith)) (by positivity)
  have he : Continuous e :=
    ((continuous_const.dist continuous_id).add
      (continuous_const.dist continuous_id)).sub continuous_const
  have he0 (y : M) : 0 ≤ e y := by
    dsimp only [e]
    linarith [dist_triangle_right p₁ p₂ y]
  have heLip (y z : M) : e y ≤ e z + 2 * dist y z := by
    dsimp only [e]
    have ht₁ := dist_triangle p₁ z y
    have ht₂ := dist_triangle p₂ z y
    rw [dist_comm z y] at ht₁ ht₂
    linarith
  by_contra hn
  have hex : 4 * a < e x := lt_of_not_ge hn
  have hne : o ≠ p₁ := by
    intro h
    have hzero' : (riemannianEDistOf g o p₁).toReal = 0 := by
      simp only [← h, riemannianEDistOf_self, ENNReal.toReal_zero]
    linarith
  have hdim : Module.finrank ℝ E ≠ 0 := by
    intro hz
    let : Subsingleton M := subsingleton_of_preconnected_of_finrank_eq_zero I hz
    exact hne (Subsingleton.elim _ _)
  let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  have hRx : ricciBoundedBelowOn g (riemannianBallOf g x 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
    apply ricciBoundedBelowOn_mono_bound (b := m * (-τ))
      (by dsimp only [m] at *; nlinarith [mul_nonneg hm (sub_nonneg.mpr hτ1)])
    apply ricciBoundedBelowOn_mono _ hRic
    intro y hy
    have hxy : dist x y < 2 := ENNReal.toReal_lt_of_lt_ofReal hy
    have hoy : dist o y < 2 * L := by linarith [dist_triangle o x y]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g o y)).mpr hoy
  have hcomp : ∀ y, a ≤ dist x y → dist x y ≤ 2 → G (dist x y) ≤ e y := by
    apply annular_comparison g hg x he hG
    · intro y hy
      change G (dist x y) ≤ e y
      rcases hy with h | h
      · change dist x y = a at h
        rw [h, hGa]
        have hh := heLip x y
        rw [h] at hh
        linarith
      · change dist x y = 2 at h
        rw [h, hG2]
        exact he0 y
    · intro y hya hy2
      change a < dist x y at hya
      change dist x y < 2 at hy2
      obtain ⟨_, ψ, hψ, hψx, hψle, hψlap⟩ :=
        exists_lower_exponential_annular_support_of_local_ricci g hg x ha
          (by norm_num : (0 : ℝ) ≤ 1) hRx hya.le hy2
      have hψx' : ψ y = Φ (dist x y - a + 1) := by
        simpa only [Φ, A, C, S, m, mul_one, hd,
          show (2 : ℝ) - a + 1 = 3 - a by ring] using hψx
      have hψle' : ∀ᶠ z in 𝓝 y, ψ z ≤ Φ (dist x z - a + 1) := by
        simpa only [Φ, A, C, S, m, mul_one, hd,
          show (2 : ℝ) - a + 1 = 3 - a by ring] using hψle
      have hψlap' : δ ≤ laplacian (LeviCivita g) g ψ y := by
        simpa only [mul_one, show (2 : ℝ) - a + 1 = 3 - a by ring] using hψlap
      let s := (L - 3) / 2
      have hs : 0 < s := by dsimp only [s]; linarith
      have hoy : dist o y ≤ 3 := by linarith [dist_triangle o x y]
      have hfar (p : M) (hp : L ≤ (riemannianEDistOf g o p).toReal) :
          s ≤ (riemannianEDistOf g p y).toReal := by
        change L ≤ dist o p at hp
        change s ≤ dist p y
        dsimp only [s]
        have ht := dist_triangle o y p
        rw [dist_comm y p] at ht
        linarith
      have hRicy : ricciBoundedBelowOn g (riemannianBallOf g o (3 + 3 * s))
          (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(Real.sqrt τ ^ 2))) := by
        rw [Real.sq_sqrt hτ]
        apply ricciBoundedBelowOn_mono _ hRic
        exact riemannianBallOf_mono g o (by dsimp only [s]; linarith)
      obtain ⟨ρ, hρ, hρx, hρle, hρlap⟩ :=
        exists_upper_triangle_excess_support_of_nearby_ricci g hg o p₁ p₂ y hs
          (Real.sqrt_nonneg _) hoy (hfar p₁ hfar₁) (hfar p₂ hfar₂) hRicy
      have hρlap' : laplacian (LeviCivita g) g ρ y ≤
          8 * m / (L - 3) + 2 * m * Real.sqrt τ := by
        convert hρlap using 1
        dsimp only [s, m]
        rw [div_div_eq_mul_div]
        ring
      let F := fun z => 2 * a * ψ z - ρ z
      have hF : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ F y := (contMDiffAt_const.mul hψ).sub hρ
      refine ⟨F, hF, ?_, ?_, ?_⟩
      · dsimp only [F, G]
        rw [hψx', hρx]
        rfl
      · filter_upwards [hψle', hρle] with z hz hz'
        have hh := mul_le_mul_of_nonneg_left hz (show 0 ≤ 2 * a by positivity)
        change 2 * a * ψ z - ρ z ≤ 2 * a * Φ (dist x z - a + 1) - e z
        change e z ≤ ρ z at hz'
        linarith
      · have hnear : ∀ᶠ z in 𝓝 y, MDifferentiableAt I 𝓘(ℝ, ℝ) ψ z :=
          ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp
            (hψ.of_le (by simp))).mono fun _ hz => hz.mdifferentiableAt (by simp)
        have hscale := laplacian_smul_at (LeviCivita g) g (2 * a) hnear
          ((gradientFun_contMDiffAt g hψ).mdifferentiableAt (by simp))
        have hsub := Geometry.Topology.laplacian_sub_of_contMDiffAt (LeviCivita g) g
          ((contMDiffAt_const (c := 2 * a)).mul hψ) hρ
        change laplacian (LeviCivita g) g F y =
          laplacian (LeviCivita g) g (fun z => 2 * a * ψ z) y -
            laplacian (LeviCivita g) g ρ y at hsub
        change laplacian (LeviCivita g) g (fun z => 2 * a * ψ z) y = _ at hscale
        rw [hscale] at hsub
        rw [hsub]
        have hl := mul_le_mul_of_nonneg_left hψlap' (show 0 ≤ 2 * a by positivity)
        linarith
  by_cases hnear : dist x o < a
  · have hh := heLip x o
    linarith
  · have hh := hcomp o (le_of_not_gt hnear) (by rw [dist_comm]; linarith)
    have hG1 : G 1 ≤ G (dist x o) := hGmono (by rwa [dist_comm])
    linarith

private theorem excess_parameters {m ε : ℝ} (hm : 0 ≤ m) (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 4 ∧ 4 * a ≤ ε ∧
      ∃ τ : ℝ, 0 < τ ∧ τ ≤ a ∧ τ ≤ 1 ∧ ∃ L : ℝ, 6 ≤ L ∧
        let C := 2 * m / a + m
        let A := C + 1
        let S := 3 - a
        let Φ := annularExponentialProfile A S
        let δ := A * Real.exp (-A * S) / (Real.exp (-A) - Real.exp (-A * S))
        τ < 2 * a * Φ (2 - a) ∧
          8 * m / (L - 3) + 2 * m * Real.sqrt τ < 2 * a * δ := by
  let a := min ε 1 / 4
  have ha : 0 < a := div_pos (lt_min hε (by norm_num)) (by norm_num)
  have ha1 : a ≤ 1 / 4 := div_le_div_of_nonneg_right (min_le_right ε 1) (by norm_num)
  have haε : 4 * a ≤ ε := by dsimp only [a]; linarith [min_le_left ε 1]
  let C := 2 * m / a + m
  let A := C + 1
  let S := 3 - a
  let Φ := annularExponentialProfile A S
  let δ := A * Real.exp (-A * S) / (Real.exp (-A) - Real.exp (-A * S))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hA : 0 < A := by dsimp only [A]; linarith
  have hS : 1 < S := by dsimp only [S]; linarith
  have hden : 0 < Real.exp (-A) - Real.exp (-A * S) := by
    apply sub_pos.mpr
    apply Real.exp_lt_exp.mpr
    nlinarith
  have hδ : 0 < δ := div_pos (mul_pos hA (Real.exp_pos _)) hden
  have hΦ : 0 < Φ (2 - a) := by
    apply div_pos _ hden
    apply sub_pos.mpr
    apply Real.exp_lt_exp.mpr
    dsimp only [S]
    nlinarith
  let B := 2 * a * δ
  let b := 2 * a * Φ (2 - a)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hb : 0 < b := by dsimp only [b]; positivity
  let v := B / (8 * (m + 1))
  have hv : 0 < v := by dsimp only [v]; positivity
  let τ := min a (min (b / 2) (min 1 (v ^ 2)))
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hτa : τ ≤ a := min_le_left _ _
  have hτb : τ ≤ b / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hτ1 : τ ≤ 1 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hτv : τ ≤ v ^ 2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  let L := 6 + 32 * (m + 1) / B
  have hL : 6 ≤ L := by
    have hh : 0 ≤ 32 * (m + 1) / B := by positivity
    dsimp only [L]
    linarith
  have hL3 : 0 < L - 3 := by linarith
  have hcancel : B * (L - 3) = 3 * B + 32 * (m + 1) := by
    dsimp only [L]
    field_simp
    ring
  have hfirst : 8 * m / (L - 3) ≤ B / 4 := by
    apply (div_le_iff₀ hL3).mpr
    nlinarith
  have hsqrt : Real.sqrt τ ≤ v := Real.sqrt_le_iff.mpr ⟨hv.le, hτv⟩
  have hvnorm : 8 * (m + 1) * v = B := by
    dsimp only [v]
    exact mul_div_cancel₀ B (by positivity)
  have hsecond : 2 * m * Real.sqrt τ ≤ B / 4 := by
    have hh := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ 2 * m by positivity)
    have hv0 := hv.le
    nlinarith
  refine ⟨a, ha, ha1, haε, τ, hτ, hτa, hτ1, L, hL, ?_, ?_⟩
  · change τ < b
    linarith
  · change 8 * m / (L - 3) + 2 * m * Real.sqrt τ < B
    linarith

/-- For every dimension and positive error, uniformly chosen constants propagate
small triangle excess from the basepoint to its closed unit ball. Curvature is
controlled only on the specified ball B_(2L)(o), and the poles may lie outside it.
This is the unit-radius form of Cheeger--Colding 1996, Proposition 6.2. -/
private theorem exists_unit_triangle_excess_constants (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ L : ℝ, 0 < L ∧
      ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E], Module.finrank ℝ E = n →
      ∀ (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type uM) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
        (g : SmoothRiemannianMetric I M), RiemannianMetricComplete g →
      ∀ o p₁ p₂ : M,
        let e := fun y => (riemannianEDistOf g p₁ y).toReal +
          (riemannianEDistOf g p₂ y).toReal - (riemannianEDistOf g p₁ p₂).toReal
        ricciBoundedBelowOn g (riemannianBallOf g o (2 * L)) (((n - 1 : ℕ) : ℝ) * (-τ)) →
        L ≤ (riemannianEDistOf g o p₁).toReal →
        L ≤ (riemannianEDistOf g o p₂).toReal → e o ≤ τ →
        ∀ x ∈ riemannianClosedBallOf g o 1, e x ≤ ε := by
  obtain ⟨a, ha, ha1, haε, τ, hτ, hτa, hτ1, L, hL, hτG, hsmall⟩ :=
    excess_parameters (m := ((n - 1 : ℕ) : ℝ)) (Nat.cast_nonneg _) hε
  refine ⟨τ, hτ, L, by linarith, ?_⟩
  intro E _ _ _ hn H _ I _ M _ _ _ _ _ _ g hg o p₁ p₂ e hRic hfar₁ hfar₂ hbase x hx
  have hRic' : ricciBoundedBelowOn g (riemannianBallOf g o (2 * L))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-τ)) := by simpa only [hn] using hRic
  have hh := excess_point_le g hg o p₁ p₂ ha ha1 hτ.le hτa hτ1 hL hfar₁ hfar₂ hRic'
  dsimp only at hh
  rw [hn] at hh
  have hx' : (riemannianEDistOf g o x).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num) hx
  exact (hh hτG hsmall hbase x hx').trans haε

/-- Cheeger--Colding 1996 Proposition 6.2: small triangle excess at the basepoint
propagates to the entire radius-R ball. The constants depend only on dimension
and error, before the manifold, metric and radius are chosen. Ricci control is
local to B_(2LR)(o); neither remote pole is required to lie in this ball. -/
theorem exists_triangle_excess_constants_of_local_ricci (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ L : ℝ, 0 < L ∧
      ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E], Module.finrank ℝ E = n →
      ∀ (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
        (M : Type uM) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
        (g : SmoothRiemannianMetric I M), RiemannianMetricComplete g →
      ∀ (o p₁ p₂ : M) (R : ℝ), 0 < R →
        let e := fun y => (riemannianEDistOf g p₁ y).toReal +
          (riemannianEDistOf g p₂ y).toReal - (riemannianEDistOf g p₁ p₂).toReal
        ricciBoundedBelowOn g (riemannianBallOf g o (2 * L * R))
          ((((n - 1 : ℕ) : ℝ) * (-τ)) / R ^ 2) →
        L * R ≤ (riemannianEDistOf g o p₁).toReal →
        L * R ≤ (riemannianEDistOf g o p₂).toReal → e o ≤ τ * R →
        ∀ x ∈ riemannianClosedBallOf g o R, e x ≤ ε * R := by
  obtain ⟨τ, hτ, L, hL, hunit⟩ := exists_unit_triangle_excess_constants.{uE, uH, uM} n hε
  refine ⟨τ, hτ, L, hL, ?_⟩
  intro E _ _ _ hn H _ I _ M _ _ _ _ _ _ g hg o p₁ p₂ R hR e hRic hfar₁ hfar₂ hbase x hx
  let a := (R⁻¹) ^ 2
  have ha : 0 < a := sq_pos_of_pos (inv_pos.mpr hR)
  let g' := scaleMetric a ha g
  have hsqrt : Real.sqrt a = R⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hR.le)
  have hball (t : ℝ) : riemannianBallOf g' o t = riemannianBallOf g o (t * R) := by
    have hh := riemannianBallOf_scaleMetric a ha g o (t * R)
    have heq : Real.sqrt a * (t * R) = t := by rw [hsqrt]; field_simp
    rwa [heq] at hh
  have hclosed : riemannianClosedBallOf g' o 1 = riemannianClosedBallOf g o R := by
    have hh := riemannianClosedBallOf_scaleMetric a ha g o R
    have heq : Real.sqrt a * R = 1 := by rw [hsqrt]; exact inv_mul_cancel₀ hR.ne'
    rwa [heq] at hh
  have hd (y z : M) : (riemannianEDistOf g' y z).toReal =
      (riemannianEDistOf g y z).toReal / R := by
    rw [show riemannianEDistOf g' y z =
      ENNReal.ofReal (Real.sqrt a) * riemannianEDistOf g y z from edistOf_scale a ha g y z,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), hsqrt]
    ring
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have hRic' : ricciBoundedBelowOn g' (riemannianBallOf g' o (2 * L))
      (((n - 1 : ℕ) : ℝ) * (-τ)) := by
    intro y hy v
    change (((n - 1 : ℕ) : ℝ) * (-τ)) * (scaleMetric a ha g).inner y v v ≤
      Geometry.Curvature.ricciTensor (scaleMetric a ha g) y v v
    rw [scaleMetric_inner, Geometry.Curvature.ricciTensor_scaleMetric]
    have hy' : y ∈ riemannianBallOf g o (2 * L * R) := by rwa [hball] at hy
    have hh := hRic y hy' v
    convert hh using 1
    dsimp only [a]
    ring
  have hbase' : (riemannianEDistOf g' p₁ o).toReal +
      (riemannianEDistOf g' p₂ o).toReal - (riemannianEDistOf g' p₁ p₂).toReal ≤ τ := by
    simp only [hd, ← add_div, ← sub_div]
    exact (div_le_iff₀ hR).mpr hbase
  have hout := hunit E hn H I M g' (hg.scaleMetric a ha) o p₁ p₂ hRic'
    (by rw [hd]; exact (le_div_iff₀ hR).mpr hfar₁)
    (by rw [hd]; exact (le_div_iff₀ hR).mpr hfar₂) hbase' x (by rwa [hclosed])
  simp only [hd, ← add_div, ← sub_div] at hout
  exact (div_le_iff₀ hR).mp hout
end DifferentialGeometry
