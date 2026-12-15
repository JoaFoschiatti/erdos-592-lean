import Decoraciones

/-!
# Proyección de la fila física según una máscara determinada

La máscara tiene un bit por posición auxiliar, no por posición física.
Un cero se interpreta con la misma ley de referencia que un hueco.
-/
noncomputable section
open Set Filter
namespace Particion592.Interaccion
open Proceso Tuplas

structure Traduce {A M G : Type} (μ : Ultrafilter A) (p : Aux A (Option M))
    (D : G → Adorno M) (F : G → Rama A) : Prop where
  transmite : (Aux.olvida p).transmite μ
  vacia : Proyecta p (Fijo none) (mudo μ)
  etiqueta : ∀ g, Proyecta p (Presente (D g)) (F g).juego
  finita : ∀ g, Pocos (D g)

variable {A M G : Type} {μ : Ultrafilter A} {p : Aux A (Option M)}
  {D : G → Adorno M} {F : G → Rama A} {n k : ℕ}
  {j : List ℕ} {b : List Bool} {t : List G}

theorem Traduce.a_fila (h : Traduce μ p D F) (ord : Rango k n j)
    (l : b.length=j.length) (c : cupo b=t.length) :
    Proyecta (Aux.cruda μ p (plazas n k j)) (concuerda D t b)
      (hilera (llenar μ n k (Tuplas.elegir b j) (t.map F))) := by
  induction n generalizing k j b t with
  | zero =>
    have e : j=[] := by
      cases j with
      | nil => rfl
      | cons =>
        have e := ord.2.1 _ List.mem_cons_self
        have t := ord.2.2 _ List.mem_cons_self
        omega
    subst j
    have z : b=[] := List.length_eq_zero_iff.mp l
    subst b
    have q : t=[] := List.length_eq_zero_iff.mp c.symm
    subst t
    intro W E K w h
    obtain ⟨_,⟨_,⟨_,rfl⟩⟩,u⟩ := h
    exact u
  | succ n ih =>
    by_cases e : k ∈ j
    · cases j with
      | nil => contradiction
      | cons m j =>
        obtain ⟨eq,no,tail⟩ := ord.cabeza e
        subst m
        rw [plazas,ite_eq_left rfl,Aux.cruda]
        cases b with
        | nil => contradiction
        | cons bit b =>
          have len := Nat.succ.inj l
          cases bit
          · rw [Tuplas.elegir,llenar_hueco (en_subtupla b no),hilera]
            exact Proyecta.unir (Q:=fun _ => hilera
              (llenar μ n (k+1) (Tuplas.elegir b j) (t.map F)))
              h.transmite h.vacia (pocos_fijo _) (Eventually.of_forall fun _ =>
                ih tail len c) mascara_omite
          cases t with
          | nil => simp [cupo] at c
          | cons g t =>
            rw [Tuplas.elegir,List.map_cons,llenar_activo,hilera]
            exact Proyecta.unir (Q:=fun _ => hilera
              (llenar μ n (k+1) (Tuplas.elegir b j) (t.map F)))
              h.transmite (h.etiqueta g) (h.finita g).presente (Eventually.of_forall fun _ =>
                ih tail len (Nat.succ.inj c)) mascara_marca
    rw [plazas_fuera e,Aux.cruda,llenar_hueco (en_subtupla b e),hilera]
    exact Proyecta.unir (p:=Aux.blanco μ ()) (Q:=fun _ => hilera
      (llenar μ n (k+1) (Tuplas.elegir b j) (t.map F)))
      (mudo_transmite μ) (Proyecta.blanco μ ()) (pocos_fijo _)
      (Eventually.of_forall fun _ => ih (ord.subir e) l c) mascara_hueco

end Particion592.Interaccion
#print axioms Particion592.Interaccion.Traduce.a_fila
