import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s58 : Sector := tomaSector% "datos/U-s58.sec"
private theorem s58f0 : s58.bien maestro := by decide +kernel
private theorem s58f1 : s58.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s58f2 : s58.busca maestro s58.grupo.t.a s58.grupo.d.a s58.grupo.a := by decide +kernel
private theorem s58f3 : s58.busca maestro s58.grupo.t.b s58.grupo.d.b s58.grupo.l := by decide +kernel
private theorem s58f4 : s58.busca maestro s58.grupo.t.c s58.grupo.d.c s58.grupo.c := by decide +kernel
private theorem s58f5 : enlaza maestro s58.grupo.t s58.grupo.d 1 s58.grupo.u := by decide +kernel
private theorem s58f6 : enlaza maestro s58.grupo.t s58.grupo.d 2 s58.grupo.v := by decide +kernel
private theorem s58f7 : enlaza maestro s58.grupo.t s58.grupo.d 3 s58.grupo.w := by decide +kernel
private theorem s58f8 : exporta maestro s58.grupo.k s58.grupo.t s58.grupo.p := by decide +kernel

private theorem control58 : Completa maestro s58 :=
  ⟨s58f0,s58f1,s58f2,s58f3,s58f4,s58f5,s58f6,s58f7,s58f8⟩

noncomputable def bloque58 : Lote := ⟨s58.grupo.k,s58.grupo.p⟩
theorem valida58 : Lote.vale maestro bloque58 := control58.serie
#print axioms valida58

end Particion592.Nucleo.Superior
