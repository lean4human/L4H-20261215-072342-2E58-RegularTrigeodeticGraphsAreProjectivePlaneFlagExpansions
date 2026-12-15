import Target
import Mathlib

private def side (x : Fin 6) : Bool := decide (x.val < 3)

private def bipartiteThree : SimpleGraph (Fin 6) where
  Adj x y := side x ≠ side y
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

private instance (x y : Fin 6) : Decidable (bipartiteThree.Adj x y) :=
  inferInstanceAs (Decidable (side x ≠ side y))

private def opposite (x : Fin 6) : Fin 6 := if side x then 3 else 0

private theorem adjacent_opposite (x : Fin 6) : bipartiteThree.Adj x (opposite x) := by
  have h : ∀ x : Fin 6, bipartiteThree.Adj x (opposite x) := by decide
  exact h x

private theorem bipartite_connected : bipartiteThree.Connected := by
  constructor
  intro x y
  by_cases h : bipartiteThree.Adj x y
  · exact h.reachable
  · have he : side x = side y := by simpa [bipartiteThree] using h
    have h₂ : bipartiteThree.Adj (opposite x) y := by
      change side (opposite x) ≠ side y
      rw [← he]
      exact (adjacent_opposite x).symm
    exact ⟨.cons (adjacent_opposite x) (.cons h₂ .nil)⟩

private theorem bipartite_three_regular (x : Fin 6) : Nat.card (bipartiteThree.neighborSet x) = 3 := by
  change Nat.card {y : Fin 6 // bipartiteThree.Adj x y} = 3
  have h : ∀ x : Fin 6, ((Finset.univ : Finset (Fin 6)).filter (bipartiteThree.Adj x)).card = 3 := by
    decide
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact h x

private theorem walk_length_one_unique {V : Type*} {G : SimpleGraph V} {x y : V}
    {p q : G.Walk x y} (hp : p.length = 1) (hq : q.length = 1) : p = q := by
  apply SimpleGraph.Walk.ext_support
  have hl (w : G.Walk x y) (h : w.length = 1) : w.support = [x,y] := by
    cases w with
    | nil => simp at h
    | cons hadj tail =>
      cases tail with
      | nil => rfl
      | cons hadj' rest => simp at h
  rw [hl p hp,hl q hq]

private theorem walk_length_two_support {V : Type*} {G : SimpleGraph V} {x y : V}
    (w : G.Walk x y) (h : w.length = 2) :
    w.support = [x,w.getVert 1,y] ∧ G.Adj x (w.getVert 1) := by
  cases w with
  | nil => simp at h
  | cons h₁ t =>
    cases t with
    | nil => simp at h
    | cons h₂ t =>
      cases t with
      | nil => exact ⟨rfl,h₁⟩
      | cons h₃ t => simp at h

private def withinSide (x : Fin 6) : Fin 3 := ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩

private theorem withinSide_injective (x y : Fin 6) (hside : side x = side y)
    (h : withinSide x = withinSide y) : x = y := by
  have hTest : ∀ x y : Fin 6, side x = side y → withinSide x = withinSide y → x = y := by
    decide
  exact hTest x y hside h

private theorem geodesic_bound (x y : Fin 6) (hxy : x ≠ y) :
    ∃ f : {w : bipartiteThree.Walk x y // w.length = bipartiteThree.dist x y} → Fin 3,
      Function.Injective f := by
  by_cases hadj : bipartiteThree.Adj x y
  · have hdist : bipartiteThree.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    refine ⟨fun _ => 0,?_⟩
    intro p q _
    exact Subtype.ext (walk_length_one_unique (p.property.trans hdist) (q.property.trans hdist))
  · have he : side x = side y := by simpa [bipartiteThree] using hadj
    have h₂ : bipartiteThree.Adj (opposite x) y := by
      change side (opposite x) ≠ side y
      rw [← he]
      exact (adjacent_opposite x).symm
    have hle : bipartiteThree.dist x y ≤ 2 :=
      SimpleGraph.dist_le (.cons (adjacent_opposite x) (.cons h₂ .nil))
    have hne0 : bipartiteThree.dist x y ≠ 0 := by
      intro h
      exact hxy (bipartite_connected.dist_eq_zero_iff.mp h)
    have hne1 : bipartiteThree.dist x y ≠ 1 :=
      fun h => hadj (SimpleGraph.dist_eq_one_iff_adj.mp h)
    have hdist : bipartiteThree.dist x y = 2 := by omega
    refine ⟨fun w => withinSide (w.val.getVert 1),?_⟩
    intro p q heq
    obtain ⟨hp,hpA⟩ := walk_length_two_support p.val (p.property.trans hdist)
    obtain ⟨hq,hqA⟩ := walk_length_two_support q.val (q.property.trans hdist)
    have hsides : side (p.val.getVert 1) = side (q.val.getVert 1) := by
      change side x ≠ side (p.val.getVert 1) at hpA
      change side x ≠ side (q.val.getVert 1) at hqA
      have h : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c := by decide
      exact h _ _ _ hpA hqA
    have hmid := withinSide_injective _ _ hsides heq
    apply Subtype.ext
    apply SimpleGraph.Walk.ext_support
    rw [hp,hq,hmid]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨v,k,K,I,hplane,hK,⟨e⟩⟩ :=
    h 6 bipartiteThree bipartite_connected ⟨3,bipartite_three_regular⟩ geodesic_bound
  have hkv := hplane.1
  have hv := hplane.2.1
  have hv7 : 7 ≤ v := by
    have hmul : 3 * 2 ≤ k * (k - 1) := Nat.mul_le_mul hkv (by omega)
    omega
  have hInj : Function.Injective (fun p : Fin v =>
      e.symm (Sum.inl (p, (⟨0,hK⟩ : Fin K)))) := by
    intro x y hxy
    have hh := e.symm.injective hxy
    exact congrArg Prod.fst (Sum.inl.inj hh)
  have hcard := Fintype.card_le_of_injective _ hInj
  simp only [Fintype.card_fin] at hcard
  omega
