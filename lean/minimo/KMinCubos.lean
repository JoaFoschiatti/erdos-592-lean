import KMinBits
import KMinMascaras
import KMinPotencial

/-!
# Comprobación simultánea de las desigualdades de una transición

Para cada altura y cada par de modos se intersectan las máscaras de
las dos parejas que participan en la acción. El desplazamiento hasta el
índice de destino es el mismo para todos los estados seleccionados.
-/
namespace Particion592.Reflejo.Minimo

def transicion (W : List Nat) (N t : Nat) (l : List Nat)
    (z : Actor) (h m n : Nat) : Bool :=
  let pago := cierra m + cierra n
  if pago=0 then true else
  if z=0 then
    pasa l (planoX (permiso W 0 1 0 h m) N t &&& planoY (permiso W 0 2 0 h n) N t)
      (avance m+N*avance n) (pago-1)
  else if z=1 then
    pasa l (planoX (permiso W 0 1 1 h m) N t &&& planoZ (permiso W 1 2 1 h n) N t)
      (avance m+N^2*avance n) (pago-1)
  else
    pasa l (planoY (permiso W 0 2 2 h m) N t &&& planoZ (permiso W 1 2 2 h n) N t)
      (N*avance m+N^2*avance n) (pago-1)

def lee (N : Nat) (l : List Nat) : Valor := fun a b c => valor l (caja N a b c)

def Completo (W : List Nat) (N t : Nat) (l : List Nat) :=
  ∀ (z : Actor) (h : Fin 3) (m n : Fin 4),
    transicion W N t l z (h.val+1) m.val n.val = true

variable {W : List Nat} {N t : Nat} {l : List Nat}

theorem obtener (tam : 2*W.length < N) (ad : N≤2^t) (p : Completo W N t l) :
    Potencial W (lee N l) := by
  have pro {h m n : Nat} (z : Actor) (hi : 0<h) (hs : h≤3) (em : m<4) (en : n<4) :
      transicion W N t l z h m n = true := by
    simpa [Nat.sub_add_cancel hi] using p z ⟨h-1,by omega⟩ ⟨m,em⟩ ⟨n,en⟩
  constructor
  · intro a b c h m n ha hb hc hi hs em en fee pm pn
    have a1 := enX ad (Nat.lt_of_le_of_lt ha tam) (Nat.lt_of_le_of_lt hb tam)
      (Nat.lt_of_le_of_lt hc tam) pm
    have a2 := enY ad (Nat.lt_of_le_of_lt ha tam) (Nat.lt_of_le_of_lt hb tam)
      (Nat.lt_of_le_of_lt hc tam) pn
    have k := pro 0 hi hs em en
    simp only [transicion, Nat.ne_of_gt fee, ↓reduceIte] at k
    have g := desigualdad (i:=caja N a b c) k (by rw [Nat.testBit_and,a1,a2];rfl)
    have e : avance m+N*avance n+caja N a b c = caja N (a+avance m) (b+avance n) c := by
      simp only [caja,Nat.mul_add];omega
    rw [e] at g
    unfold lee
    omega
  · intro a b c h m n ha hb hc hi hs em en fee pm pn
    have a1 := enX ad (Nat.lt_of_le_of_lt ha tam) (Nat.lt_of_le_of_lt hb tam)
      (Nat.lt_of_le_of_lt hc tam) pm
    have a2 := enZ ad (Nat.lt_of_le_of_lt ha tam) (Nat.lt_of_le_of_lt hb tam)
      (Nat.lt_of_le_of_lt hc tam) pn
    have k := pro 1 hi hs em en
    simp only [transicion, Nat.ne_of_gt fee, show (1:Actor)≠0 by decide, ↓reduceIte] at k
    have g := desigualdad (i:=caja N a b c) k (by rw [Nat.testBit_and,a1,a2];rfl)
    have e : avance m+N^2*avance n+caja N a b c = caja N (a+avance m) b (c+avance n) := by
      simp only [caja,Nat.mul_add];omega
    rw [e] at g
    unfold lee
    omega
  · intro a b c h m n ha hb hc hi hs em en fee pm pn
    have a1 := enY ad (Nat.lt_of_le_of_lt ha tam) (Nat.lt_of_le_of_lt hb tam)
      (Nat.lt_of_le_of_lt hc tam) pm
    have a2 := enZ ad (Nat.lt_of_le_of_lt ha tam) (Nat.lt_of_le_of_lt hb tam)
      (Nat.lt_of_le_of_lt hc tam) pn
    have k := pro 2 hi hs em en
    simp only [transicion, Nat.ne_of_gt fee, show (2:Actor)≠0 by decide,
      show (2:Actor)≠1 by decide, ↓reduceIte] at k
    have g := desigualdad (i:=caja N a b c) k (by rw [Nat.testBit_and,a1,a2];rfl)
    have e : N*avance m+N^2*avance n+caja N a b c = caja N a (b+avance m) (c+avance n) := by
      simp only [caja,Nat.mul_add];omega
    rw [e] at g
    unfold lee
    omega

end Particion592.Reflejo.Minimo
#print axioms Particion592.Reflejo.Minimo.obtener
