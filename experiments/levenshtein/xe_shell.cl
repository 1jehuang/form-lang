__attribute__((intel_reqd_sub_group_size(16)))
__kernel void screen(__global uchar *hits) {
 uint i=get_global_id(0); hits[i]=((i*0x13579U)^0x12345678U)==12345;
}
