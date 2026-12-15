import Progreso
import Coste

/-!
# Tres partidas independientes y las dos vistas de cada vértice

El criterio de mezcla es una afirmación sobre listas terminadas. El
teorema permite usarlo con planes que leen toda la historia de la partida.
Los tres pares pueden dar valores distintos a un vértice en las
prolongaciones provisionales. Los valores finales se hacen coincidir.
-/
namespace Particion592.Interaccion

open Prefijos Reflejo
variable {V : Type} {g : Reglas V} {G : V → V → Prop}

def Mezcla (g : Reglas V) : Prop :=
  ∀ l₀₁ l₀₂ l₁₀ l₁₂ l₂₀ l₂₁ v₀₁ v₀₂ v₁₀ v₁₂ v₂₀ v₂₁,
    g 0 1 l₀₁ l₁₀ v₀₁ v₁₀ → g 0 2 l₀₂ l₂₀ v₀₂ v₂₀ → g 1 2 l₁₂ l₂₁ v₁₂ v₂₁ →
    ∃ q : Historia, total inicial q ∧ ver 0 q=juntos l₀₁ l₀₂ ∧
      ver 1 q=juntos l₁₀ l₁₂ ∧ ver 2 q=juntos l₂₀ l₂₁

def Correctas (g : Reglas V) (G : V → V → Prop) :=
  ∀ i j, i<j → ∀ l t x y, g i j l t x y → G x y

namespace Mesa
variable {m : Mesa V}

theorem Valida.prolongable (h : Valida m g) (sim : Simetria g) (mezcla : Mezcla g) :
    ∃ q, total inicial q ∧ locales m.h q := by
  have pr := fun i j l => (h.par i j l).prolongar sim l
  obtain ⟨t,u,_,_,t0,u1,g1⟩ := pr 0 1 (by decide)
  obtain ⟨a,b,_,_,a0,b2,g2⟩ := pr 0 2 (by decide)
  obtain ⟨x,y,_,_,x1,y2,g3⟩ := pr 1 2 (by decide)
  obtain ⟨q,v,i,j,k⟩ := mezcla _ _ _ _ _ _ _ _ _ _ _ _ g1 g2 g3
  refine ⟨q,v,?_⟩
  intro s
  rcases Prefijos.tres s with rfl|rfl|rfl
  · rw [i];exact (h.juntas 0).prefijo t0 a0
  · rw [j];exact (h.juntas 1).prefijo u1 x1
  · rw [k];exact (h.juntas 2).prefijo b2 y2

def valor (m : Mesa V) (z : V) (i : Actor) :=
  match (m.d i).1 with
  | .abierta .. => z
  | .cerrada _ v => v

theorem Valida.coincide (h : Valida m g) (fin : m.estado.cerrado) (z : V)
    (i j : Actor) {l : Lista} {v : V} (r : (m.lado i j).posible l v) : m.valor z i=v := by
  obtain ⟨a,b,x,f,u⟩ := (h.juntas i).cierra ((h.activo i).trans (fin i))
  unfold valor
  rw [f]
  obtain ⟨t,_,p⟩ := r
  unfold lado cual at p
  rw [f,u] at p
  split at p <;> exact p.2

theorem Valida.terminal (h : Valida m g) (sim : Simetria g) (ok : Correctas g G)
    (fin : m.estado.cerrado) (z : V) (i j : Actor) (l : i<j) :
    G (m.valor z i) (m.valor z j) := by
  have ne : i≠j := by intro e;subst j;exact Nat.lt_irrefl _ l
  obtain ⟨u,v,x,y,a,b,t⟩ := (h.par i j ne).prolongar sim ne
  rw [h.coincide fin z i j a,h.coincide fin z j i b]
  exact ok i j l u v x y t

theorem conclusion (h : Valida m g) (sim : Simetria g)
    (mezcla : Mezcla g) (ok : Correctas g G) :
    ∃ x y z, G x y ∧ G x z ∧ G y z := by
  obtain ⟨_,_,z,_,_,_,_⟩ := (h.par 0 1 (by decide)).prolongar sim (by decide)
  let E : Ejecucion (Mesa V) (Duo V) V G := {
    avance := Baja
    termina := buena
    estado := Mesa.d
    inicio := m
    historia := Mesa.h
    conserva := fun q => Valida q g
    base := h
    propia := fun _ v => v.legal
    prolongable := fun _ v => v.prolongable sim mezcla
    realiza := fun _ v _ t => v.progreso sim t
    punto := fun q => q.valor z
    pareja := fun _ v f => v.terminal sim ok f z }
  exact E.triangulo

end Mesa

def arranque (p : Actor → Dialogo V × Dialogo V) : Mesa V :=
  ⟨[],fun i => (.abierta [] (p i).1,.abierta [] (p i).2)⟩

theorem partida_inicial (p : Actor → Dialogo V × Dialogo V)
    (a : ∀ i, Acopla i (izq i) (der i) (p i).1 (p i).2)
    (b : Favorable (g 0 1) (.abierta [] (p 0).1) (.abierta [] (p 1).1))
    (c : Favorable (g 0 2) (.abierta [] (p 0).2) (.abierta [] (p 2).1))
    (d : Favorable (g 1 2) (.abierta [] (p 1).2) (.abierta [] (p 2).2)) :
    (arranque p).Valida g := by
  refine ⟨.vacia _,fun _ => rfl,fun i => ⟨comienzo _ _,a i⟩,?_⟩
  intro i j n
  rcases Prefijos.tres i with rfl|rfl|rfl <;> rcases Prefijos.tres j with rfl|rfl|rfl
  · exact (n rfl).elim
  · exact .inl ⟨rfl,b⟩
  · exact .inl ⟨rfl,c⟩
  · exact .inr ⟨rfl,b⟩
  · exact (n rfl).elim
  · exact .inl ⟨rfl,d⟩
  · exact .inr ⟨rfl,c⟩
  · exact .inr ⟨rfl,d⟩
  · exact (n rfl).elim

theorem tres_partidas (p : Actor → Dialogo V × Dialogo V)
    (a : ∀ i, Acopla i (izq i) (der i) (p i).1 (p i).2)
    (sim : Simetria g) (mezcla : Mezcla g) (ok : Correctas g G)
    (b : Favorable (g 0 1) (.abierta [] (p 0).1) (.abierta [] (p 1).1))
    (c : Favorable (g 0 2) (.abierta [] (p 0).2) (.abierta [] (p 2).1))
    (d : Favorable (g 1 2) (.abierta [] (p 1).2) (.abierta [] (p 2).2)) :
    ∃ x y z, G x y ∧ G x z ∧ G y z :=
  Mesa.conclusion (partida_inicial p a b c d) sim mezcla ok

end Particion592.Interaccion
#check Particion592.Interaccion.tres_partidas
#print axioms Particion592.Interaccion.tres_partidas
