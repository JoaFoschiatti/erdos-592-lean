import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s29 : Sector := tomaSector% "datos/U-s29.sec"
private theorem s29f0 : s29.bien maestro := by decide +kernel
private theorem s29f1 : s29.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s29f2 : s29.busca maestro s29.grupo.t.a s29.grupo.d.a s29.grupo.a := by decide +kernel
private theorem s29f3 : s29.busca maestro s29.grupo.t.b s29.grupo.d.b s29.grupo.l := by decide +kernel
private theorem s29f4 : s29.busca maestro s29.grupo.t.c s29.grupo.d.c s29.grupo.c := by decide +kernel
private theorem s29f5 : enlaza maestro s29.grupo.t s29.grupo.d 1 s29.grupo.u := by decide +kernel
private theorem s29f6 : enlaza maestro s29.grupo.t s29.grupo.d 2 s29.grupo.v := by decide +kernel
private theorem s29f7 : enlaza maestro s29.grupo.t s29.grupo.d 3 s29.grupo.w := by decide +kernel
private theorem s29f8 : exporta maestro s29.grupo.k s29.grupo.t s29.grupo.p := by decide +kernel

private theorem control29 : Completa maestro s29 :=
  ⟨s29f0,s29f1,s29f2,s29f3,s29f4,s29f5,s29f6,s29f7,s29f8⟩

noncomputable def bloque29 : Lote := ⟨s29.grupo.k,s29.grupo.p⟩
theorem valida29 : Lote.vale maestro bloque29 := control29.serie
#print axioms valida29

end Particion592.Nucleo.Superior
