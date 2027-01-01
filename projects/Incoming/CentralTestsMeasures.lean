/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing comparison.
-/
import CentralTestsWeights
import RicciFlow.Analysis.Elliptic.ConcaveResolvent
import RicciFlow.Analysis.Elliptic.StokesStep

/-! # One regular endpoint controls all the classes on the initial interval

Move the background of each mean test together with the potential.
The whole segment except its initial point then has the smooth volume
law. Comparison with the last and middle values gives both mass bounds.
-/

open Set Filter Real MeasureTheory
open scoped ContDiff ComplexOrder ENNReal

namespace MMPCheck

variable {S I : Type*} [TopologicalSpace S] [MeasurableSpace S] [T2Space S] [BorelSpace S]

/-- Keep the carrier, center, averaging measure and scale fixed.
Only the mean excess of the background varies. -/
theorem central_strict_means {D : I → LeviMean S} {p : I → ℝ} {x : S}
    {f g : S → ℝ} {a : ℝ}
    (weak : HasMeanBoundAt (fun i => { D i with background := p i }) 0 x f)
    (strict : HasStrictMeans D x g) (ha : 0 < a) (one : a ≤ 1) :
    HasStrictMeans (fun i => { D i with background := (1 - a) * p i + a * (D i).background })
      x (fun y => (1 - a) * f y + a * g y) := by
  obtain ⟨U, hu, cf, tf⟩ := weak
  obtain ⟨c, hc, V, hv, cg, tg⟩ := strict
  refine ⟨a * c, mul_pos ha hc, U ∩ V, inter_mem hu hv, ?_, fun i hi => ?_⟩
  · exact (continuousOn_const.mul (cf.mono inter_subset_left)).add
      (continuousOn_const.mul (cg.mono inter_subset_right))
  have hl : (D i).carrier ⊆ U := hi.trans inter_subset_left
  have hr : (D i).carrier ⊆ V := hi.trans inter_subset_right
  have l : f (D i).center + 0 * (D i).scale ≤ (∫ y, f y ∂(D i).μ) + p i := tf i hl
  have r := tg i hr
  have fi := (D i).integrable (cf.mono hl)
  have gi := (D i).integrable (cg.mono hr)
  unfold LeviMean.Tests at r
  change (1 - a) * f (D i).center + a * g (D i).center + a * c * (D i).scale ≤
    (∫ y, (1 - a) * f y + a * g y ∂(D i).μ) + ((1 - a) * p i + a * (D i).background)
  rw [integral_add (fi.const_mul _) (gi.const_mul _), integral_const_mul, integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr one),
    mul_le_mul_of_nonneg_left r ha.le]

/-- The affine lower inequality and the uniform mass bound used by the
outgoing tests. No volume law at time zero is needed. -/
theorem central_affine_measures
    {G E : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {C : RegularMassChart G S n}
    {B : G → Matrix (Fin n) (Fin n) ℂ} {A : ℝ → I → LeviMean S} {p : I → ℝ}
    {P : ℝ → Set (G → ℝ)} {m : ℝ → (G → ℝ) → Measure G} {σ : Measure G}
    {T : ℝ} (ht : 0 < T)
    (model : ∀ s ∈ Ioc 0 T, (C.atTime B s).HasStokesModel E (A s) σ (P s) (m s))
    (aff : ∀ s ∈ Ioc 0 T, A s = fun i => { A T i with
      background := (1 - s / T) * p i + s / T * (A T i).background })
    {f : S → ℝ} (cf : Continuous f)
    (weak : ∀ y ∈ range C.inclusion,
      HasMeanBoundAt (fun i => { A T i with background := p i }) 0 y f)
    (sf : ∀ x, ContDiffAt ℝ ∞ ((f ∘ C.inclusion) ∘ C.chart x) 0)
    (pf : ∀ x, (C.spatialMatrix (f ∘ C.inclusion) x).PosSemidef)
    {w : G → ℝ} (reg : w ∈ (C.atTime B T).regularOutputs (A T)) :
    let V := fun t x => (1 - t / T) * f (C.inclusion x) + t / T * w x
    (∀ s ∈ Ioc 0 T, V s ∈ P s ∧ ENNReal.ofReal ((s / T) ^ n) • m T w ≤ m s (V s)) ∧
      ∀ s ∈ Ioc 0 T, ∀ v ∈ P s,
        (m s v).real univ ≤ (2 : ℝ) ^ n * (m (T / 2) (V (T / 2))).real univ := by
  obtain ⟨sw, pw, g, cg, rfl, strict⟩ := reg
  intro V
  have hT : T ∈ Ioc 0 T := ⟨ht, le_rfl⟩
  have hm : T / 2 ∈ Ioc 0 T := ⟨half_pos ht, (half_lt_self ht).le⟩
  have endVol := ((model T hT).volume g cg strict sw).2.2.2
  have law (s : ℝ) (hs : s ∈ Ioc 0 T) : V s ∈ P s ∧
      m s (V s) = σ.withDensity (fun x =>
        ENNReal.ofReal ((C.atTime B s).spatialMatrix (V s) x).topCoefficient) := by
    let u := fun y => (1 - s / T) * f y + s / T * g y
    have cu : Continuous u := (continuous_const.mul cf).add (continuous_const.mul cg)
    have su (x) : ContDiffAt ℝ ∞ ((u ∘ C.inclusion) ∘ C.chart x) 0 :=
      (contDiffAt_const.mul (sf x)).add (contDiffAt_const.mul (sw x))
    have test (y) (hy : y ∈ range C.inclusion) : HasStrictMeans (A s) y u := by
      rw [aff s hs]
      exact central_strict_means (D := A T) (p := p) (weak y hy) (strict y hy)
        (div_pos hs.1 ht) ((div_le_one ht).mpr hs.2)
    have out := (model s hs).volume u cu test su
    exact ⟨out.1, out.2.2.2⟩
  have cmp (s : ℝ) (hs : s ∈ Ioc 0 T) (x : G) :=
    central_affine_coefficients (C := C) (B := B) (g := f ∘ C.inclusion) (w := g ∘ C.inclusion)
      ht hs x (sf x) (sw x) (pf x) (pw x)
  constructor
  · intro s hs
    refine ⟨(law s hs).1, ?_⟩
    rw [endVol, (law s hs).2, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    apply withDensity_mono
    refine ae_of_all _ fun x => ?_
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (pow_nonneg (div_pos hs.1 ht).le _)]
    exact ENNReal.ofReal_le_ofReal (cmp s hs x).1
  intro s hs v hv
  have dom : m s (V s) ≤ ENNReal.ofReal ((2 : ℝ) ^ n) • m (T / 2) (V (T / 2)) := by
    rw [(law s hs).2, (law _ hm).2, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    apply withDensity_mono
    refine ae_of_all _ fun x => ?_
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ n)]
    exact ENNReal.ofReal_le_ofReal (cmp s hs x).2
  have fin := (model _ hm).disks.finite _ (law _ hm).1
  have le := dom univ
  rw [Measure.smul_apply, smul_eq_mul] at le
  have bound := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin) le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 : ℝ) ^ n)] at bound
  rw [measureReal_def, (model s hs).disks.mass _ hv _ (law s hs).1]
  exact bound

end MMPCheck
