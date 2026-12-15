import Foco

/-!
# El paso con una sola rama compartida

Las bandas del lado exterior rodean el otro lado entero. Las del
interior solo necesitan estar separadas del centro del exterior.
-/
noncomputable section
open Set Filter
namespace Particion592.Interaccion.Espina
open Proceso Reflejo

variable {A M N : Type} {μ : Ultrafilter A} {U : Ultrafilter ℕ}
    {p : Aux A (List M)} {q : Aux A (List N)} {s t : Ventana}
    {x y : Rama A} {i a b : Actor} {l r : List (Rama A)} {k : ℕ}

theorem zona_rep (x : Rama A) (n : ℕ) : zona (List.replicate n x) ⊆ x.zona := by
  induction n with
  | zero => exact empty_subset _
  | succ n ih => rw [List.replicate_succ];exact zona_cons.mpr ⟨Subset.rfl,ih⟩

theorem zona_central (p : Aux A (List M)) (x : Rama A) (s : Ventana) (u v : ℕ) :
    zona (List.replicate u (tintar s.pre p) ++ x::List.replicate v (tintar s.pos p)) ⊆
      s.con x.zona :=
  by
    refine zona_agregar (zona_cons.mpr ⟨?_,?_⟩) ?_ _
    · exact fun _ h => Or.inl (Or.inr h)
    · exact fun _ h => Or.inr (zona_rep _ _ h)
    exact fun _ h => Or.inl (Or.inl h)

theorem coser_centro {t' : List (Rama A)} (g : Afin i a b μ x y) (r : Precede x.zona (zona t'))
    (v : Precede y.zona (zona l)) (z : Cosen i a b μ l t') :
    Cosen i a b μ (x::l) (y::t') := by
  obtain ⟨_,_,h⟩ := z
  exact ⟨_,_,.ambas g r v h⟩

theorem sola (lib : U.toFilter ≤ atTop) (g : Afin i a b μ x y) :
    Afin i a b (padron U μ) (pasa U μ x) (pasa U μ y) := by
  have u : Alinea i a b μ [x] [y] [true] [true] :=
    .ambas g (precede_a_vacia _) (precede_a_vacia _) .nil
  exact (u.acoplar lib).ampliar (zona_cons.mpr ⟨Subset.rfl,empty_subset _⟩)
    (zona_cons.mpr ⟨Subset.rfl,empty_subset _⟩)

theorem una_banda (e : (Aux.olvida p).transmite μ) (g : Afin i a b μ x y)
    (m : Enmarca i a b s y.zona) (j k : ℕ) :
    Cosen i a b μ (List.replicate j (tintar s.pre p) ++
      x::List.replicate k (tintar s.pos p)) [y] := by
  have nil : Cosen i a b μ [] [] := ⟨_,_,.nil⟩
  have t := nil.izq (tinta_valida s.pos e) m.2.1 (precede_a_vacia _) k
  rw [List.append_nil] at t
  have u := coser_centro g (precede_a_vacia _)
    (m.2.2.2.restringir Subset.rfl (zona_rep _ k)) t
  exact u.izq (tinta_valida s.pre e) m.1
    (m.2.2.1.restringir Subset.rfl (zona_cons.mpr ⟨Subset.rfl,empty_subset _⟩)) j

theorem dos_bandas (e : (Aux.olvida p).transmite μ) (f : (Aux.olvida q).transmite μ)
    (g : Afin i a b μ x y) (m : Enmarca i a b s (t.con y.zona)) (n : Enmarca i b a t x.zona)
    (j k u v : ℕ) :
    Cosen i a b μ
      (List.replicate j (tintar s.pre p) ++ x::List.replicate k (tintar s.pos p))
      (List.replicate u (tintar t.pre q) ++ y::List.replicate v (tintar t.pos q)) := by
  have nil : Cosen i a b μ [] [] := ⟨_,_,.nil⟩
  have c := nil.izq (tinta_valida s.pos e) m.2.1 (precede_a_vacia _) k
  rw [List.append_nil] at c
  have x1 := zona_rep (tintar s.pos p) k
  have y1 := zona_rep (tintar t.pos q) v
  have z := c.der (tinta_valida t.pos f) n.2.1
    (m.2.2.2.restringir (fun _ w => Or.inr w) x1) v
  rw [List.append_nil] at z
  have aux := coser_centro g (n.2.2.2.restringir Subset.rfl y1)
    (m.2.2.2.restringir (fun _ w => Or.inl (Or.inr w)) x1) z
  have pre : Precede t.pre (zona (x::List.replicate k (tintar s.pos p))) := by
    intro h hh w hw
    rcases hw with r|r
    · exact n.2.2.1 _ hh _ r
    exact m.2.2.2 _ (Or.inl (Or.inl hh)) _ (x1 r)
  have d := aux.der (tinta_valida t.pre f) n.1 pre u
  exact d.izq (tinta_valida s.pre e) m.1 (m.2.2.1.restringir Subset.rfl
    (zona_central q y t u v)) j

theorem con_entrada (lib : U.toFilter ≤ atTop) (e : (Aux.olvida p).transmite μ)
    (g : Afin i a b μ x y) (m : Enmarca i a b s y.zona) :
    Afin i a b (padron U μ) (marcoFila U μ p s x) (pasa U μ y) := by
  have h := marco_valido U e s (x:=x) ⟨g.izq,g.trans1⟩
  have t := avanza_blanca U (x:=y) ⟨g.der,g.trans2⟩
  refine ⟨h.1,t.1,h.2,t.2,?_⟩
  intro V k l a b w
  apply Acopla.pide1
  intro z
  obtain ⟨j,m1,u⟩ := real_fila p x s z
  have d := una_banda e g m j m1
  rw [← u] at d
  obtain ⟨_,_,o⟩ := d
  exact ((o.acoplar lib).ampliar (fila_buena e s (x:=x) ⟨g.izq,g.trans1⟩ z.val).2
    (zona_cons.mpr ⟨Subset.rfl,empty_subset _⟩)).tocar _ _ a b w

theorem dos_entradas (lib : U.toFilter ≤ atTop) (e : (Aux.olvida p).transmite μ)
    (f : (Aux.olvida q).transmite μ) (g : Afin i a b μ x y)
    (m : Enmarca i a b s (t.con y.zona)) (n : Enmarca i b a t x.zona) :
    Afin i a b (padron U μ) (marcoFila U μ p s x) (marcoFila U μ q t y) := by
  apply ordinarias_conjuntas (I:=↥centradas) (J:=↥centradas)
    (L:=fun v => v.val.map (celda p s x)) (R:=fun v => v.val.map (celda q t y)) lib
  · exact fun z => fila_buena e s ⟨g.izq,g.trans1⟩ z.val
  · exact fun z => fila_buena f t ⟨g.der,g.trans2⟩ z.val
  intro z r
  obtain ⟨l,k,h⟩ := real_fila p x s z
  obtain ⟨u,v,o⟩ := real_fila q y t r
  change Cosen i a b μ _ _
  rw [h,o]
  exact dos_bandas e f g m n l k u v

end Particion592.Interaccion.Espina
#print axioms Particion592.Interaccion.Espina.dos_entradas
