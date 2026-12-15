import LocCaso17
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso17
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg103extra : Nat := tomaNumero% "datos/P17-103.extra"
noncomputable def pg103M : Mundo := presenta baseL 103 pg103extra

private noncomputable def pg103G : Grupo := tomaGrupo% "datos/P17-103.serie"
private theorem pg103Gf0 : pg103G.t.bien pg103M.n pg103M.w := by decide +kernel
private theorem pg103Gf1 : buscar pg103M pg103G.b pg103G.mascara pg103G.t.a pg103G.d.a pg103G.a := by decide +kernel
private theorem pg103Gf2 : buscar pg103M pg103G.b pg103G.mascara pg103G.t.b pg103G.d.b pg103G.l := by decide +kernel
private theorem pg103Gf3 : buscar pg103M pg103G.b pg103G.mascara pg103G.t.c pg103G.d.c pg103G.c := by decide +kernel
private theorem pg103Gf4 : enlaza pg103M pg103G.t pg103G.d 1 pg103G.u := by decide +kernel
private theorem pg103Gf5 : enlaza pg103M pg103G.t pg103G.d 2 pg103G.v := by decide +kernel
private theorem pg103Gf6 : enlaza pg103M pg103G.t pg103G.d 3 pg103G.w := by decide +kernel
private theorem reglaspg103G : Reglas pg103M pg103G :=
  ⟨pg103Gf0,pg103Gf1,pg103Gf2,pg103Gf3,pg103Gf4,pg103Gf5,pg103Gf6⟩

private noncomputable def pg103F : Placa := tomaPlaca% "datos/P17-103.placa"
private theorem pg103Ff0 : pg103F.normal := by decide +kernel
private theorem pg103Ff1 : sinLetras pg103F.n pg103F.nodos := by decide +kernel
private theorem pg103Ff2 : pg103F.giros := by decide +kernel
private theorem pg103Ff3 : seguidas pg103F.m pg103F.nodos pg103F.cola pg103F.reforzar := by decide +kernel
private theorem pg103Ff4 : presenteEn pg103F.n pg103F.nodos pg103F.pago pg103F.acierto := by decide +kernel
private theorem pg103Ff5 : presenteEn pg103F.n pg103F.nodos pg103F.falta pg103F.fallo := by decide +kernel
private theorem pg103Ff6 : buscar pg103M pg103G.b pg103G.mascara pg103F.idiomas pg103F.destinos pg103F.busqueda := by decide +kernel
private theorem pg103Ff7 : saltos pg103M pg103F.n pg103F.nodos pg103F.falta pg103F.idiomas pg103F.destinos := by decide +kernel
private theorem pg103Ff8 : bordes pg103M.n pg103F.n pg103G.t pg103F.nodos pg103F.pago pg103F.cola := by decide +kernel
private theorem pg103Ff9 : pg103F.publica := by decide +kernel
private theorem listapg103F : Lista pg103M pg103G pg103F :=
  ⟨pg103Ff0,pg103Ff1,pg103Ff2,pg103Ff3,pg103Ff4,pg103Ff5,pg103Ff6,pg103Ff7,pg103Ff8,pg103Ff9⟩

private noncomputable def pg103T : TablaProducto := tomaProducto% "datos/P17-103.prod"
private theorem pg103Tf0 : pg103M.w=28 := by decide +kernel
private theorem pg103Tf1 : acaba pg103M.n pg103T.t := by decide +kernel
private theorem pg103Tf2 : registro pg103M.m pg103T.inicio.cant pg103T.t pg103T.inicio.datos := by decide +kernel
private theorem pg103Tf3 : indica pg103M.m pg103T.lista pg103T.inicio.control := by decide +kernel
private theorem pg103Tf4 : carga pg103M.m pg103T.lista pg103T.t pg103T.v pg103T.completar := by decide +kernel
private theorem pg103Tf5 : buscar pg103M pg103T.b pg103T.mascara pg103T.t.a pg103T.d.x pg103T.da := by decide +kernel
private theorem pg103Tf6 : buscar pg103M pg103T.b pg103T.mascara pg103T.t.b pg103T.d.y pg103T.db := by decide +kernel
private theorem pg103Tf7 : enLetra pg103M pg103T.t pg103T.d 1 pg103T.uno := by decide +kernel
private theorem pg103Tf8 : enLetra pg103M pg103T.t pg103T.d 2 pg103T.dos := by decide +kernel
private theorem pg103Tf9 : enLetra pg103M pg103T.t pg103T.d 3 pg103T.tres := by decide +kernel
private theorem pg103Tf10 : porTres pg103M pg103T.t pg103T.v pg103T.d pg103T.separador := by decide +kernel
private theorem prodpg103T : Probada pg103M pg103T :=
  ⟨pg103Tf0,pg103Tf1,pg103Tf2,pg103Tf3,pg103Tf4,pg103Tf5,pg103Tf6,pg103Tf7,pg103Tf8,pg103Tf9,pg103Tf10⟩

private noncomputable def pg103Y0 : Coleccion Testigo := tomaTestigos% "datos/P17-103-0.ped"
private theorem okpg103Y0 : pg103Y0.todas
    (Testigo.ver columnas pg103F.carta pg103T.inicio sinGiros) := by decide +kernel

private noncomputable def pg103Y1 : Coleccion Testigo := tomaTestigos% "datos/P17-103-1.ped"
private theorem okpg103Y1 : pg103Y1.todas
    (Testigo.ver columnas pg103F.carta pg103T.inicio sinGiros) := by decide +kernel

private noncomputable def pg103Y2 : Coleccion Testigo := tomaTestigos% "datos/P17-103-2.ped"
private theorem okpg103Y2 : pg103Y2.todas
    (Testigo.ver columnas pg103F.carta pg103T.inicio sinGiros) := by decide +kernel

noncomputable def pg103Banco : Banco := (Coleccion.rama (bancoP pg103Y0) (Coleccion.rama (bancoP pg103Y1) (bancoP pg103Y2)))

theorem pg103Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg103M A 103) :
    Acredita (Excepcion A columnas) pg103Banco := by
  have a := listapg103F.menu reglaspg103G (M:=A) h
  have u := prodpg103T.correcta (M:=A) h z
  exact (acreditar (aceptaP z a u (no_gira _) okpg103Y0) (acreditar (aceptaP z a u (no_gira _) okpg103Y1) (aceptaP z a u (no_gira _) okpg103Y2)))

#print axioms pg103Verificado

end Particion592.Nucleo.Caso17
