import Calendario

/-!
# Las tres lecturas independientes de un perfil

Las funciones de aceptación reciben cada una una sola cinta. Una misma
fase transmite el control de una cinta a otra por el orden de los turnos,
la identidad del emisor de la doble y la bandera. La única cinta que
escoge la longitud de la alternancia de una fase es la activa.
-/

namespace Particion592.Reflejo

inductive Papel where
  | activo
  | primero
  | segundo

/-- Las dos últimas dobles de la cola BA tienen posición fija.
La terminación de A se representa por 'fin'. -/
inductive Perfil where
  | fin
  | izq (p : Cota) (g : Bool) (sig : Perfil)
  | der (p : Cota) (g : Bool) (sig : Perfil)

def Perfil.numero : Perfil → Nat
  | .fin => 1
  | .izq _ _ s => s.numero+1
  | .der _ _ s => s.numero+1

def Perfil.valido : Perfil → Prop
  | .fin => True
  | .izq p _ s | .der p _ s => (∀ x, 1 ≤ p x ∧ p x ≤ 4) ∧ s.valido

abbrev Mira := Papel → Diario → Prop

def principal (a b d o : Actor) (p : Cota) (g h : Bool) (sig : Mira) (t : Diario) :=
  ∃ z v, t=z++v ∧ Hasta d o a b z ∧ Activas p g z ∧
       alcanza p d z ∧ (h=true → alcanza p o z) ∧ sig .primero v

def doble (d : Actor) (p : Cota) (sig : Mira) (t : Diario) :=
  ∃ q v, t=(d,q)::v ∧ (q=4 ∨ q=p d) ∧ sig .segundo v

def espera (o : Actor) (p : Cota) (h : Bool) (sig : Mira) (t : Diario) :=
  ∃ r v, t=(o,r)::v ∧ p o ≤ r ∧ (h=true → r=4 ∨ r=p o) ∧ sig .activo t

def lector : Perfil → Actor → Actor → Actor → Bool → Mira
  | .fin, a, _, _, _ => fun
      | .activo, t => t=[(a,4)]
      | .primero, t => t=[(a,4)]
      | .segundo, t => t=[]
  | .izq p h f, a, b, c, g =>
    let sig := lector f b c a h
    fun
      | .activo => principal a b a b p g h sig
      | .primero => doble a p sig
      | .segundo => espera b p h sig
  | .der p h f, a, b, c, g =>
    let sig := lector f a c b h
    fun
      | .activo => principal a b b a p g h sig
      | .primero => espera a p h sig
      | .segundo => doble b p sig

theorem sincronizar {P : Perfil} (bien : P.valido)
    {a b c : Actor} {g : Bool} {t l k : Diario}
    (ab : lector P a b c g .activo t) (ac : lector P a b c g .primero l)
    (bc : lector P a b c g .segundo k) :
    Fases a b c g t l k P.numero := by
  induction P generalizing a b c g t l k with
  | fin =>
    simp only [lector] at ab ac bc
    subst t l k
    exact .ultima
  | izq p h f ih =>
    rw [Perfil.valido] at bien
    simp only [lector,principal,doble,espera] at ab ac bc
    obtain ⟨z,v,rfl,alt,act,al,da,m⟩ := ab
    obtain ⟨q,s,rfl,pas,n⟩ := ac
    obtain ⟨r,w,rfl,pend,ex,u⟩ := bc
    exact .primero alt (p:=p) (g':=h) ⟨bien.1,act,pas,pend,ex,al,da⟩ (ih bien.2 u m n)
  | der p h f ih =>
    rw [Perfil.valido] at bien
    simp only [lector,principal,doble,espera] at ab ac bc
    obtain ⟨z,v,rfl,alt,act,al,da,m⟩ := ab
    obtain ⟨q,s,rfl,pas,n⟩ := bc
    obtain ⟨r,w,rfl,pend,ex,u⟩ := ac
    exact .segundo alt (p:=p) (g':=h) ⟨bien.1,act,pas,pend,ex,al,da⟩ (ih bien.2 u m n)

def acepta (P : Perfil) (w : List Nat) (x y : Actor) (j : Papel) :=
  ∃ t, corresponde x y w t ∧ lector P 0 1 2 false j t

def tres (P : Perfil) (w : List Nat) :=
  acepta P w 0 1 .activo ∧ acepta P w 0 2 .primero ∧ acepta P w 1 2 .segundo

theorem suficientes {P : Perfil} {D : Nat} {w : List Nat}
    (bien : P.valido) (lim : P.numero ≤ D+3) (h : tres P w) : realizable w D := by
  obtain ⟨⟨_,t,ab⟩,⟨_,l,ac⟩,⟨_,k,bc⟩⟩ := h
  exact (sincronizar bien ab ac bc).realizar lim t l k

theorem por_perfil {P : Perfil} {D : Nat} {w : List Nat}
    (impar : w.length%2=1) (bien : P.valido) (lim : P.numero ≤ D+3)
    (h : tres P w ∨ tres P w.reverse) : realizable w D :=
  h.elim (suficientes bien lim) fun e => (simetria impar).mp (suficientes bien lim e)

end Particion592.Reflejo
#check Particion592.Reflejo.por_perfil
#print axioms Particion592.Reflejo.por_perfil
