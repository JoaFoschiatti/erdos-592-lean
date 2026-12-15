import Senales

/-!
# Del intercambio bloque a bloque a los tres diálogos
-/
namespace Particion592.Interaccion
open Prefijos Reflejo

variable {V : Type} {G : V → V → Prop}

/-- La historia de un solo par debe ser su propia proyección de una
lectura legal con la guía dada. Los otros dos pares de este testigo
no imponen ningún requisito de color. -/
def regla (G : V → V → Prop) (r : List Clave) : Reglas V :=
  fun i j l t x y => G x y ∧ ∃ q : Partes, total inicial (concatenar q) ∧ guia inicial q=r ∧
    l=lista i j 0 q ∧ t=lista j i 0 q

theorem simetrica (f : ∀ {x y}, G x y → G y x) (r : List Clave) : Simetria (regla G r) := by
  intro i j _
  funext x y a b
  apply propext
  constructor
  · rintro ⟨h,q,u,v,t,s⟩
    exact ⟨f h,q,u,v,s,t⟩
  rintro ⟨h,q,u,v,t,s⟩
  exact ⟨f h,q,u,v,s,t⟩

theorem acepta (r : List Clave) : Correctas (regla G r) G :=
  fun _ _ _ _ _ _ _ q => q.1

theorem consistente (r : List Clave) : Mezcla (regla G r) := by
  rintro _ _ _ _ _ _ _ _ _ _ _ _ ⟨_,l,h1,k1,rfl,rfl⟩
    ⟨_,t,h2,k2,rfl,rfl⟩ ⟨_,u,h3,k3,rfl,rfl⟩
  obtain ⟨s,e,_,q1,q2,q3⟩ := mezclar_historias h1 h2 h3
    (k1.trans k2.symm) (k1.trans k3.symm)
  have a : ∀ i, ver i (concatenar s) =
      juntos (lista i (izq i) 0 s) (lista i (der i) 0 s) :=
    fun i => (intercalar i e.1 _).symm
  refine ⟨_,e,?_,?_,?_⟩
  · rw [a 0]
    change juntos (enumerar 0 0 (proyeccion 0 s)) (enumerar 0 0 (proyeccion 1 s)) = _
    rw [q1,q2];rfl
  · rw [a 1]
    change juntos (enumerar 1 0 (proyeccion 0 s)) (enumerar 1 0 (proyeccion 2 s)) = _
    rw [q1,q3];rfl
  · rw [a 2]
    change juntos (enumerar 2 0 (proyeccion 1 s)) (enumerar 2 0 (proyeccion 2 s)) = _
    rw [q2,q3];rfl

theorem por_guia (f : ∀ {x y}, G x y → G y x) (r : List Clave)
    (p : Actor → Dialogo V × Dialogo V)
    (a : ∀ i, Acopla i (izq i) (der i) (p i).1 (p i).2)
    (b : Favorable (regla G r 0 1) (.abierta [] (p 0).1) (.abierta [] (p 1).1))
    (c : Favorable (regla G r 0 2) (.abierta [] (p 0).2) (.abierta [] (p 2).1))
    (d : Favorable (regla G r 1 2) (.abierta [] (p 1).2) (.abierta [] (p 2).2)) :
    ∃ x y z, G x y ∧ G x z ∧ G y z :=
  tres_partidas p a (simetrica f r) (consistente r) (acepta r) b c d

theorem falta_papel (f : ∀ {x y}, G x y → G y x)
    (tri : ∀ x y z, G x y → G x z → G y z → False)
    (r : List Clave) (p : Actor → Dialogo V × Dialogo V)
    (a : ∀ i, Acopla i (izq i) (der i) (p i).1 (p i).2) :
    (¬Favorable (regla G r 0 1) (.abierta [] (p 0).1) (.abierta [] (p 1).1)) ∨
    (¬Favorable (regla G r 0 2) (.abierta [] (p 0).2) (.abierta [] (p 2).1)) ∨
    (¬Favorable (regla G r 1 2) (.abierta [] (p 1).2) (.abierta [] (p 2).2)) := by
  apply Classical.byContradiction
  intro h
  have w := por_guia (G:=G) f r p a
  obtain ⟨x,y,z,u,v,t⟩ := w
    (Classical.byContradiction (fun n => h (.inl n)))
    (Classical.byContradiction (fun n => h (.inr (.inl n))))
    (Classical.byContradiction (fun n => h (.inr (.inr n))))
  exact tri x y z u v t

end Particion592.Interaccion
#check Particion592.Interaccion.por_guia
#print axioms Particion592.Interaccion.por_guia
#print axioms Particion592.Interaccion.falta_papel
