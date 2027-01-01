/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineFactorSpatialCompletion

/-! # Completing the actual zero section of a dense signed action

The metric on the zero section is induced by the prescribed ambient embedding.
The distance hypothesis is the Pythagorean law for that same embedding and action;
it does not identify ambient distance with intrinsic distance implicitly.
-/
noncomputable section
open Set Function UniformSpace
open scoped ENNReal NNReal
universe u v
namespace RicciFlow.VolumeDichotomy

/-- The original zero section, with its unchanged subtype topology and the
metric induced by the actual ambient embedding. -/
abbrev signedZeroSectionMetric {M : Type u} [TopologicalSpace M]
    {Y : Type v} [MetricSpace Y] (b : M → ℝ) (m : M → Y)
    (hm : Topology.IsEmbedding m) : MetricSpace {x : M // b x = 0} :=
  Topology.IsEmbedding.comapMetricSpace (fun x : {x : M // b x = 0} => m x.val)
    (hm.comp Topology.IsEmbedding.subtypeVal)

/-- A dense signed action with the actual ambient Pythagorean law completes
to the ambient space. Agreement includes every original atlas point, not
only the zero section. Empty spaces require no arbitrary choice of basepoint. -/
theorem exists_signed_action_completion {M : Type u} [TopologicalSpace M]
    {Y : Type v} [MetricSpace Y] [CompleteSpace Y]
    (b : M → ℝ) (φ : ℝ → M → M) (m : M → Y)
    (hm : Topology.IsEmbedding m) (hd : DenseRange m)
    (hzero : ∀ x, φ 0 x = x)
    (hadd : ∀ a c x, φ a (φ c x) = φ (a + c) x)
    (height : ∀ a x, b (φ a x) = b x + a)
    (hp : ∀ (y z : {x : M // b x = 0}) (a c : ℝ),
      edist (m (φ a y.val)) (m (φ c z.val)) =
        ((edist (m y.val) (m z.val)) ^ 2 + (edist a c) ^ 2) ^ (1 / 2 : ℝ)) :
    let : MetricSpace {x : M // b x = 0} := signedZeroSectionMetric b m hm
    ∃ e : WithLp 2 (Completion {x : M // b x = 0} × ℝ) ≃ᵢ Y,
      (∀ (y : {x : M // b x = 0}) a,
        e (WithLp.toLp 2 ((y : Completion {x : M // b x = 0}),a)) = m (φ a y.val)) ∧
      ∀ x : M, ∃ y : {x : M // b x = 0}, y.val = φ (-b x) x ∧
        e (WithLp.toLp 2 ((y : Completion {x : M // b x = 0}),b x)) = m x := by
  let : MetricSpace {x : M // b x = 0} := signedZeroSectionMetric b m hm
  let f : WithLp 2 ({x : M // b x = 0} × ℝ) → Y :=
    fun p => m (φ p.snd p.fst.val)
  have hf : Isometry f := by
    intro p q
    have h := WithLp.prod_edist_eq_add (p := 2)
      (α := {x : M // b x = 0}) (β := ℝ) (by norm_num) p q
    have he (y z : {x : M // b x = 0}) : edist y z = edist (m y.val) (m z.val) := rfl
    exact (hp p.fst q.fst p.snd q.snd).trans
      (by simpa only [he, ENNReal.toReal_ofNat, ENNReal.rpow_two] using h.symm)
  have hbase (x : M) : b (φ (-b x) x) = 0 := by rw [height]; ring
  have hback (x : M) : φ (b x) (φ (-b x) x) = x := by
    rw [hadd, add_neg_cancel, hzero]
  have hr : range m ⊆ range f := by
    rintro _ ⟨x,rfl⟩
    exact ⟨WithLp.toLp 2 ((⟨φ (-b x) x,hbase x⟩ : {x : M // b x = 0}),b x),
      congrArg m (hback x)⟩
  have hd' : DenseRange f := by
    intro y
    exact closure_mono hr (hd y)
  let e := closedLineSpatialCompletionIsometry f hf hd'
  have he (y : {x : M // b x = 0}) (a : ℝ) :
      e (WithLp.toLp 2 ((y : Completion {x : M // b x = 0}),a)) = m (φ a y.val) :=
    closedLineSpatialCompletionIsometry_apply f hf hd' y a
  refine ⟨e,he,fun x => ⟨⟨φ (-b x) x,hbase x⟩,rfl,?_⟩⟩
  exact (he _ (b x)).trans (congrArg m (hback x))

end RicciFlow.VolumeDichotomy
