import Montaje

/-!
# Las ventanas de los cinco montajes

Las horas son nombres fijos de fases, por lo que una fase puede ser
vacía. En el caso interior el primer actor usa dos descripciones según
que sus hojas ocupen un solo bloque o varios.
-/
noncomputable section
open Set
namespace Particion592.Interaccion.Espina
open Reflejo Prefijos

def P (i j : Actor) (t : Nat) : Senal := ⟨t,i,false,fun k => decide (j=k)⟩
def D (i : Actor) (t : Nat) : Senal := ⟨t,i,false,fun _ => true⟩
def F (i : Actor) (t : Nat) : Senal := ⟨t,i,true,fun _ => true⟩

def nula : Ventana := ⟨∅,∅,finite_empty,finite_empty⟩
def antesV (z : Senal) : Ventana := ⟨{z},∅,finite_singleton _,finite_empty⟩
def despuesV (z : Senal) : Ventana := ⟨∅,{z},finite_empty,finite_singleton _⟩
def dosV (z w : Senal) : Ventana := ⟨{z},{w},finite_singleton _,finite_singleton _⟩

def ultimo (x e : Senal) := Papel.lleno (antesV x) (antesV x) e
def primero (x e : Senal) := Papel.lleno (despuesV x) (despuesV x) e

def doblePuesto (i j k : Actor) (pre d pos fin : Nat) : Puesto :=
  ⟨ultimo (P i j pre) (D i d),primero (P i k pos) (D i d),F i fin⟩

def A0 : Puesto := ⟨.vacio,.vacio,F 0 0⟩
def B0 : Puesto := ⟨.vacio,.vacio,F 1 1⟩
def C0 : Puesto := ⟨.vacio,.vacio,F 2 2⟩

def A1 : Puesto := ⟨.lleno nula nula (D 0 0),.lleno nula nula (D 0 0),F 0 4⟩
def B1 : Puesto := ⟨.vacio,.solo (P 1 2 1),F 1 3⟩
def C1 : Puesto := C0

def AE := doblePuesto 0 1 2 0 1 3 5
def BE := doblePuesto 1 0 2 0 2 6 7
def CE := doblePuesto 2 0 1 3 4 6 8

def AI (unBloque : Bool) : Puesto :=
  if unBloque then
    ⟨.lleno nula (antesV (P 0 1 0)) (D 0 5),
     .lleno nula (antesV (P 0 2 2)) (D 0 5),F 0 10⟩
  else
    ⟨.lleno (antesV (P 0 1 0)) (dosV (P 0 1 4) (P 0 1 8)) (D 0 5),
     ultimo (P 0 2 2) (D 0 5),F 0 10⟩

def BI : Puesto :=
  ⟨.lleno (dosV (P 1 0 0) (P 1 0 8)) (dosV (P 1 0 0) (P 1 0 4)) (D 1 1),
   primero (P 1 2 6) (D 1 1),F 1 9⟩

def CI := doblePuesto 2 0 1 2 3 6 7

theorem sin_marcar : A0.bien 0 ∧ B0.bien 1 ∧ C0.bien 2 := by
  have h (i : Actor) (t : Nat) : Puesto.bien ⟨.vacio,.vacio,F i t⟩ i :=
    ⟨rfl,rfl,.ninguno,by simp [Papel.region]⟩
  exact ⟨h _ _,h _ _,h _ _⟩

private theorem pre_activo (i j k : Actor) (ne : j≠k) (t : Nat) :
    Exclusiva i j k {P i j t} := by simp [Exclusiva,P,ne]

private theorem solo_antes {i j k : Actor} {r d p : Nat} (ne : j≠k)
    (a : r<d) (b : d<p) :
    Orientados i j k (ultimo (P i j r) (D i d)) (primero (P i k p) (D i d)) := by
  have t := a.trans b
  refine .ambos rfl rfl rfl rfl (.inl ?_) (.inl ?_)
  · simp [antesV,despuesV,Enmarca,Exclusiva,Precede,Ventana.con,marco,P,D,ne,ne.symm,a,b,t]
  simp [antesV,despuesV,Enmarca,Exclusiva,Precede,Ventana.con,marco,P,D,ne,ne.symm,a,b,t]

theorem en_extremos {i j k : Actor} {r d p f : Nat}
    (e : j=izq i) (g : k=der i) (a : r<d) (b : d<p) (c : p<f) :
    (doblePuesto i j k r d p f).bien i := by
  subst j k
  refine ⟨rfl,rfl,solo_antes (vecinos i).2.2 a b,?_⟩
  simp [doblePuesto,ultimo,primero,Papel.region,antesV,despuesV,Ventana.con,marco,
    P,D,F,c,b.trans c,a.trans (b.trans c)]

theorem puestos_ext : AE.bien 0 ∧ BE.bien 1 ∧ CE.bien 2 :=
  ⟨en_extremos rfl rfl (by decide) (by decide) (by decide),
    en_extremos rfl rfl (by decide) (by decide) (by decide),
    en_extremos rfl rfl (by decide) (by decide) (by decide)⟩

theorem puestos_uno : A1.bien 0 ∧ B1.bien 1 ∧ C1.bien 2 := by
  refine ⟨⟨rfl,rfl,.ambos rfl rfl rfl rfl (.inl ?_) (.inl ?_),?_⟩,
    ⟨rfl,rfl,.otro (pre_activo 1 2 0 (by decide) 1),?_⟩,sin_marcar.2.2⟩
  all_goals simp [A1,B1,Papel.region,nula,Ventana.con,marco,Enmarca,Exclusiva,Precede,P,D,F]

theorem puesto_AI (w : Bool) : (AI w).bien 0 := by
  cases w
  · refine ⟨rfl,rfl,.ambos rfl rfl rfl rfl (.inr ?_) (.inl ?_),?_⟩
    all_goals simp [AI,ultimo,izq,der,Papel.region,antesV,dosV,Ventana.con,marco,
      Enmarca,Exclusiva,Precede,P,D,F]
  refine ⟨rfl,rfl,.ambos rfl rfl rfl rfl (.inl ?_) (.inl ?_),?_⟩
  all_goals simp [AI,izq,der,Papel.region,antesV,nula,Ventana.con,marco,Enmarca,Exclusiva,Precede,P,D,F]

theorem puesto_BI : BI.bien 1 := by
  refine ⟨rfl,rfl,.ambos rfl rfl rfl rfl (.inr ?_) (.inl ?_),?_⟩
  all_goals simp [BI,primero,izq,der,Papel.region,despuesV,dosV,Ventana.con,marco,
    Enmarca,Exclusiva,Precede,P,D,F]

theorem puesto_CI : CI.bien 2 := en_extremos rfl rfl (by decide) (by decide) (by decide)

end Particion592.Interaccion.Espina
#print axioms Particion592.Interaccion.Espina.puesto_AI
#print axioms Particion592.Interaccion.Espina.puesto_BI
