module WallAttach 0a594ae2cbfaa70b7e85f23cce479a76873baff6a9c44e8c047f489612758d5d
proc wallPick 4 rw---/rwadm efiInvoke efiVideoRange
flow wallPick Plan_wallPick
proc wallAttach 2 rw---/rwadm efiInvoke efiVideoRange wallPick
flow wallAttach Plan_wallAttach
cut wallAttach scan Plan_wallAttach_scan base w query buf n chosen
law wallUniqueChecked : WallUnique
module WallMode 937f5330d8ddd253c1a13a2cba0b78a79f8f38b63f5fc856891fe29001a163e5
proc wallMode 2 -w---/rw--- efiPanel
flow wallMode Plan_wallMode
law wallExact : WallExact
proc efiWall 2 rw---/rwadm efiInvoke efiVideoRange wallAttach wallMode
flow efiWall Plan_efiWall
