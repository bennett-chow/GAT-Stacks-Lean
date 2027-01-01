module

public import Continuation.KirbySiebenmannLocalOverlap.OverlapEmbedding
public import Mathlib.Order.Filter.Finite

/-! # Uniform fiber embedding representatives on finite chart overlaps -/

public section
noncomputable section

open Set Topology TopologicalSpace Filter

namespace Smoothability.TopologicalMicrobundleChart

variable {B X E J : Type*} [TopologicalSpace B] [TopologicalSpace X]
  [NormedAddCommGroup E] {s : C(B, X)} {p : C(X, B)}

/-- The compact-open families realize the original transitions on a common closed fiber
ball, where they satisfy the identity and composition laws simultaneously. -/
def RealizesTransitionsOn (c : J → TopologicalMicrobundleChart E s p)
    (U : Opens B) (hU : ∀ i, U ≤ (c i).baseSet) (W : Opens U) (r : ℝ)
    (A : J → J → C(W, C(E, E))) : Prop :=
  (∀ i j y, IsOpenEmbedding (A i j y) ∧ A i j y 0 = 0) ∧
  (∀ (y : W) (v : E), ‖v‖ ≤ r →
    (∀ i j, (y.val, v) ∈ ((c i).transitionOn (c j) U (hU i) (hU j)).chart.source ∧
      (c j).chart ((c i).chart.symm (y.val.val, v)) = (y.val.val, A i j y v)) ∧
    (∀ i, A i i y v = v) ∧
    (∀ i j k, A j k y (A i j y v) = A i k y v))

private theorem exists_open_closedBall_of_eventually {Y : Type*} [TopologicalSpace Y]
    (b : Y) (P : Y × E → Prop) (hP : ∀ᶠ z in 𝓝 (b, (0 : E)), P z) :
    ∃ W : Opens Y, b ∈ W ∧ ∃ r > 0, ∀ (y : W) (v : E), ‖v‖ ≤ r → P (y.val, v) := by
  obtain ⟨u, t, hu, hbu, ht, ht0, hut⟩ := mem_nhds_prod_iff'.mp hP
  obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp (ht.mem_nhds ht0)
  refine ⟨⟨u, hu⟩, hbu, a / 2, half_pos ha, ?_⟩
  intro y v hv
  apply hut
  refine ⟨y.property, hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  exact hv.trans_lt (half_lt_self ha)

private theorem germ_eventually {Y : Type*} [TopologicalSpace Y]
    {e f : SectionNeighborhoodEquiv (productZeroSectionMap Y E) (productProjectionMap Y E)
      (productZeroSectionMap Y E) (productProjectionMap Y E)}
    (h : SectionNeighborhoodEquiv.GermEq e f) (b : Y) :
    ∀ᶠ z in 𝓝 (b, (0 : E)), e.chart z = f.chart z := by
  obtain ⟨O, hsec, _, heq⟩ := h
  have hn : (O : Set (Y × E)) ∈ 𝓝 (b, 0) := O.isOpen.mem_nhds (hsec b)
  exact Filter.Eventually.mono hn fun _ hz => heq hz

variable [NormedSpace ℝ E]

/-- Around each point of a finite common chart overlap there is a single positive fiber radius
on which all the original chart changes admit continuous embedding lifts respecting every
composition, including those with repeated indices. -/
theorem exists_local_embedding_cocycle [Finite J] (c : J → TopologicalMicrobundleChart E s p)
    (U : Opens B) (hU : ∀ i, U ≤ (c i).baseSet) (b : U) :
    ∃ W : Opens U, b ∈ W ∧ ∃ r > 0, ∃ A : J → J → C(W, C(E, E)),
      RealizesTransitionsOn c U hU W r A := by
  classical
  let T := fun i j => (c i).transitionOn (c j) U (hU i) (hU j)
  choose V hb a ha L hL hreal using fun i j => (T i j).exists_local_openEmbedding_family b
  have hpair : ∀ᶠ z : U × E in 𝓝 (b, 0),
      ∀ i j, z.1 ∈ V i j ∧ ‖z.2‖ < a i j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    exact (continuous_fst.continuousAt.eventually ((V i j).isOpen.mem_nhds (hb i j))).and
      (continuous_snd.norm.continuousAt.eventually (isOpen_Iio.mem_nhds (by simpa using ha i j)))
  have himage : ∀ᶠ z : U × E in 𝓝 (b, 0),
      ∀ i j k, ‖((T i j).chart z).2‖ < a j k := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    have hzero : (T i j).chart (b, 0) = (b, 0) := (T i j).map_section b
    have hc := (T i j).chart.continuousAt ((T i j).source_section b)
    apply hc.snd.norm.eventually (isOpen_Iio.mem_nhds ?_)
    change ‖((T i j).chart (b, 0)).2‖ < a j k
    simpa only [hzero, norm_zero] using ha j k
  have hcomp : ∀ᶠ z : U × E in 𝓝 (b, 0),
      ∀ i j k, (T j k).chart ((T i j).chart z) = (T i k).chart z := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    exact germ_eventually ((c i).transitionOn_cocycle_germ (c j) U (hU i) (hU j) (c k) (hU k)) b
  have hid : ∀ᶠ z : U × E in 𝓝 (b, 0), ∀ i, (T i i).chart z = z := by
    exact eventually_all.mpr fun i => germ_eventually ((c i).transitionOn_self_germ U (hU i)) b
  obtain ⟨W, hbW, r, hr, hball⟩ := exists_open_closedBall_of_eventually b _
    (hpair.and (himage.and (hid.and hcomp)))
  have hWV (i j : J) (y : W) : y.val ∈ V i j :=
    ((hball y 0 (by simpa using hr.le)).1 i j).1
  let incl (i j : J) : C(W, V i j) := ⟨fun y => ⟨y.val, hWV i j y⟩, by fun_prop⟩
  let A (i j : J) := (L i j).comp (incl i j)
  refine ⟨W, hbW, r, hr, A, fun i j y => hL i j (incl i j y), ?_⟩
  intro y v hv
  obtain ⟨hp, him, hi, ht⟩ := hball y v hv
  have hagree (i j : J) (w : E) (hw : ‖w‖ ≤ a i j) :
      (y.val, w) ∈ (T i j).chart.source ∧ (T i j).chart (y.val, w) = (y.val, A i j y w) :=
    hreal i j (incl i j y) w hw
  have hstep (i j : J) := hagree i j v (hp i j).2.le
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have he := (c i).transitionOn_coordinates (c j) U (hU i) (hU j) (y.val, v) (hstep i j).1
    change (((T i j).chart (y.val, v)).1.val, ((T i j).chart (y.val, v)).2) = _ at he
    rw [(hstep i j).2] at he
    exact ⟨(hstep i j).1, he.symm⟩
  · intro i
    exact congrArg Prod.snd ((hstep i i).2.symm.trans (hi i))
  · intro i j k
    have hsize := (him i j k).le
    rw [(hstep i j).2] at hsize
    have h := ht i j k
    rw [(hstep i j).2, (hagree j k (A i j y v) hsize).2, (hstep i k).2] at h
    exact congrArg Prod.snd h

end Smoothability.TopologicalMicrobundleChart

namespace Smoothability

open IndexTheory.Donaldson

/-- All nine transition families of three original TOP4 diagonal charts agree with their
actual coordinate changes, identities and composites on one closed ball over one open. -/
theorem exists_local_diagonal_triple_overlap_embedding_cocycle
    {M : Type*} [TopologicalSpace M]
    (c : Fin 3 → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (b : ↥(⨅ i, (c i).baseSet)) :
    ∃ W : Opens ↥(⨅ i, (c i).baseSet), b ∈ W ∧ ∃ r > 0,
      ∃ A : Fin 3 → Fin 3 → C(W, C(Model4, Model4)),
        TopologicalMicrobundleChart.RealizesTransitionsOn c (⨅ i, (c i).baseSet)
          (fun i => iInf_le _ i) W r A :=
  TopologicalMicrobundleChart.exists_local_embedding_cocycle c _ _ b

end Smoothability
